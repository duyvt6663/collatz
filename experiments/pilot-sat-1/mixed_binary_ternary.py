#!/usr/bin/env python3
"""A reconstructed mixed binary-ternary string-rewriting simulator for Collatz.

The paper was not reachable from this sandbox (all outbound HTTPS went through a
proxy that returned HTTP 403), so this is a reconstruction from the standard
mixed binary/ternary pair-conversion construction, not a verified transcription
of arXiv:2105.14697.  All arithmetic identities used by the six pair rules are
checked independently below.

Representation (digits are stored least-significant first).  For B states the
place values are

    P_B = 1, 2, 6, 12, 36, 72, ...        P_B[i] = 6^(i//2) * (1 if i even else 2)

with digit bases 2, 3, 2, 3, ...; i.e. even positions are binary and odd
positions are ternary.  For the intermediate T state the place values are

    Q_T = 1, 3, 6, 18, 36, 108, ...       Q_T[i] = 6^(i//2) * (1 if i even else 3)

with digit bases 3, 2, 3, 2, ... .  The B state is the canonical numeral of the
current Collatz value.  The T state is an intermediate word whose value is
n/2 (even branch) or 3n+1 (odd branch).  The six pair rules convert each
adjacent T pair (a,b), with a in {0,1,2} and b in {0,1}, to a B pair (c,d),
c in {0,1}, d in {0,1,2}, preserving the value

    a*Q_even + b*Q_odd = c*P_even + d*P_odd

up to the common factor 6^k.  A final pad/trim/finalize pass produces the
canonical B numeral.
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
import time
from pathlib import Path

# The reconstructed rule families.  R1 and R2 are the two Collatz branches;
# R3--R8 are the six local mixed-radix pair conversions; R9--R11 are the
# deterministic normalization pass that pads an odd T word, trims redundant
# most-significant zero digits, and changes the T phase marker back to B.
RULES = [
    ("R1", "B0 -> T", "even branch: drop low binary digit 0 (n -> n/2)"),
    ("R2", "B1 -> T11", "odd branch: insert a low 1 (n -> 3n+1)"),
    ("R3", "T00 -> 00T", "T pair (0,0) -> B pair (0,0)"),
    ("R4", "T01 -> 11T", "T pair (0,1) -> B pair (1,1)"),
    ("R5", "T10 -> 10T", "T pair (1,0) -> B pair (1,0)"),
    ("R6", "T11 -> 02T", "T pair (1,1) -> B pair (0,2)"),
    ("R7", "T20 -> 01T", "T pair (2,0) -> B pair (0,1)"),
    ("R8", "T21 -> 12T", "T pair (2,1) -> B pair (1,2)"),
    ("R9", "pad odd T word", "append a most-significant 0 so all T digits pair"),
    ("R10", "trim 0T -> T", "drop a redundant most-significant 0 digit"),
    ("R11", "T -> B", "finish conversion and return to the B phase"),
]

# (T even digit, T odd digit) -> (B even digit, B odd digit), with rule id.
PAIR_RULES = {
    (0, 0): ((0, 0), "R3"),
    (0, 1): ((1, 1), "R4"),
    (1, 0): ((1, 0), "R5"),
    (1, 1): ((0, 2), "R6"),
    (2, 0): ((0, 1), "R7"),
    (2, 1): ((1, 2), "R8"),
}

RULE_IDS = [r[0] for r in RULES]


def b_weight(i: int) -> int:
    """Place value of position i in the B representation, i starting at 0."""
    return 6 ** (i // 2) * (1 if i % 2 == 0 else 2)


def t_weight(i: int) -> int:
    """Place value of position i in the intermediate T representation."""
    return 6 ** (i // 2) * (1 if i % 2 == 0 else 3)


def b_base(i: int) -> int:
    return 2 if i % 2 == 0 else 3


def t_base(i: int) -> int:
    return 3 if i % 2 == 0 else 2


def to_b(n: int) -> list[int]:
    """Canonical B digits of n >= 1, least-significant first."""
    if n < 1:
        raise ValueError("n must be a positive integer")
    digits: list[int] = []
    i = 0
    while n:
        base = b_base(i)
        digits.append(n % base)
        n //= base
        i += 1
    while len(digits) > 1 and digits[-1] == 0:
        digits.pop()
    return digits


def value_b(digits: list[int]) -> int:
    """Value of a B digit list, least-significant first."""
    total = 0
    for i, d in enumerate(digits):
        if not 0 <= d < b_base(i):
            raise ValueError(f"B digit {d} out of range at position {i}")
        total += d * b_weight(i)
    return total


def value_t(digits: list[int]) -> int:
    """Value of a T digit list, least-significant first (used for checks)."""
    total = 0
    for i, d in enumerate(digits):
        if not 0 <= d < t_base(i):
            raise ValueError(f"T digit {d} out of range at position {i}")
        total += d * t_weight(i)
    return total


def collatz_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def collatz_orbit(n: int) -> list[int]:
    orbit = [n]
    while orbit[-1] != 1:
        orbit.append(collatz_step(orbit[-1]))
    return orbit


def _bump(counts: dict[str, int], rule: str, amount: int = 1) -> None:
    counts[rule] = counts.get(rule, 0) + amount


def macro_step(digits: list[int], counts: dict[str, int] | None = None) -> tuple[list[int], int]:
    """Apply one reconstructed macro-rewrite of the Collatz map.

    The input and output are canonical B digit lists.  The deterministic
    strategy applies the 11 rule families in the order fixed by the word:
    branch (R1 or R2), optional pad (R9), the six pair conversions (R3--R8),
    trim (R10), and finalize (R11).  Returns (new B digits, max digits seen).
    """
    if counts is None:
        counts = {}
    if not digits or digits[0] not in (0, 1):
        raise ValueError("a B numeral must start with a binary digit 0 or 1")
    if digits == [1]:
        raise ValueError("the normal form 1 is not rewritten")

    max_len = len(digits)

    # Branch rules R1 and R2.
    if digits[0] == 0:
        _bump(counts, "R1")
        t = digits[1:]
    else:
        _bump(counts, "R2")
        t = [1] + digits
    if not t:
        t = [0]
    max_len = max(max_len, len(t))

    # R9: a T word must have an even number of digits so that every position
    # belongs to one of the six pairs.  A zero at a new most-significant
    # position does not change the value.
    if len(t) % 2:
        _bump(counts, "R9")
        t = t + [0]
        max_len = max(max_len, len(t))

    # R3--R8: local pair conversion.  For the pair at positions (2k,2k+1),
    # weights are Q_T[2k]=(3^k), Q_T[2k+1]=3*3^k and P_B[2k]=6^k,
    # P_B[2k+1]=2*6^k.  We only need the bounded pair value a+3b <= 5.
    out: list[int] = []
    for k in range(0, len(t), 2):
        a, b = t[k], t[k + 1]
        if (a, b) not in PAIR_RULES:
            raise ValueError(f"T pair ({a},{b}) is outside the six-rule table")
        (c, d), rule = PAIR_RULES[(a, b)]
        if a + 3 * b != c + 2 * d:
            raise AssertionError(f"pair identity failed for ({a},{b}) -> ({c},{d})")
        _bump(counts, rule)
        out.extend((c, d))
    max_len = max(max_len, len(out))

    # R10: remove redundant most-significant zero digits.  This is the local
    # "0T -> T" rule at the right edge of the output word; it does not change
    # the represented value.
    while out and out[-1] == 0:
        _bump(counts, "R10")
        out.pop()
    if not out:
        out = [0]

    # R11: T phase -> B phase.
    _bump(counts, "R11")
    return out, max_len


def verify_pair_identities() -> dict:
    """Check the six pair rules symbolically on their bounded digit ranges."""
    rows = []
    for (a, b), ((c, d), rule) in PAIR_RULES.items():
        rows.append(
            {
                "rule": rule,
                "t_digits_even_odd": [a, b],
                "b_digits_even_odd": [c, d],
                "t_pair_value": a + 3 * b,
                "b_pair_value": c + 2 * d,
                "equal": a + 3 * b == c + 2 * d,
            }
        )
    return {"pair_rules": rows, "all_equal": all(r["equal"] for r in rows)}


def verify_branch_identities(limit: int) -> dict:
    """Check that the branch word has exactly the right integer value.

    Even n: the T word after dropping the low 0 has value n/2.
    Odd n: the T word 1 followed by the B digits has value 3n+1.
    Also checks B round trips.
    """
    roundtrip_failures = []
    even_failures = []
    odd_failures = []
    for n in range(1, limit):
        b = to_b(n)
        if value_b(b) != n:
            roundtrip_failures.append(n)
            continue
        if n % 2 == 0:
            t = b[1:]
            if value_t(t) != n // 2:
                even_failures.append(n)
        else:
            t = [1] + b
            if value_t(t) != 3 * n + 1:
                odd_failures.append(n)
    return {
        "n_range": f"1..{limit - 1}",
        "b_roundtrip_failures": len(roundtrip_failures),
        "even_branch_value_failures": len(even_failures),
        "odd_branch_value_failures": len(odd_failures),
        "first_roundtrip_failures": roundtrip_failures[:10],
        "first_even_failures": even_failures[:10],
        "first_odd_failures": odd_failures[:10],
    }


def verify_one(n: int) -> dict:
    """Run one full rewrite check against the ordinary Collatz orbit."""
    orbit = collatz_orbit(n)
    digits = to_b(n)
    counts: dict[str, int] = {}
    steps = 0
    raw_uses = 0
    max_len = len(digits)

    if value_b(digits) != n:
        return {
            "n": n,
            "status": "encoding_round_trip_mismatch",
            "collatz_steps": len(orbit) - 1,
            "macro_steps": 0,
            "raw_rule_uses": 0,
            "max_word_len": max_len,
        }

    while digits != [1]:
        if steps >= len(orbit) - 1:
            return {
                "n": n,
                "status": "rewrite_longer_than_collatz_orbit",
                "collatz_steps": len(orbit) - 1,
                "macro_steps": steps,
                "raw_rule_uses": raw_uses,
                "max_word_len": max_len,
            }
        before_value = value_b(digits)
        if before_value != orbit[steps]:
            return {
                "n": n,
                "status": f"value_mismatch_before_step_{steps}",
                "collatz_steps": len(orbit) - 1,
                "macro_steps": steps,
                "raw_rule_uses": raw_uses,
                "max_word_len": max_len,
            }
        new_digits, step_max_len = macro_step(digits, counts)
        steps += 1
        raw_uses = sum(counts.values())
        max_len = max(max_len, step_max_len)
        expected = collatz_step(before_value)
        got = value_b(new_digits)
        if got != expected:
            return {
                "n": n,
                "status": f"value_mismatch_after_step_{steps}",
                "collatz_steps": len(orbit) - 1,
                "macro_steps": steps,
                "raw_rule_uses": raw_uses,
                "max_word_len": max_len,
            }
        digits = new_digits

    if steps != len(orbit) - 1:
        return {
            "n": n,
            "status": "step_count_mismatch",
            "collatz_steps": len(orbit) - 1,
            "macro_steps": steps,
            "raw_rule_uses": raw_uses,
            "max_word_len": max_len,
        }
    return {
        "n": n,
        "status": "ok",
        "collatz_steps": len(orbit) - 1,
        "macro_steps": steps,
        "raw_rule_uses": raw_uses,
        "max_word_len": max_len,
        "final_digits": digits,
        "rule_counts": counts,
    }


def trace_one(n: int, path: Path) -> None:
    """Write a human-readable step-by-step trace for one starting value."""
    orbit = collatz_orbit(n)
    digits = to_b(n)
    lines = [
        f"# Rewrite trace for n={n}",
        "# B digits are least-significant first. value() is the ordinary B value.",
        "# Each macro step is one ordinary Collatz step.",
        "",
        f"step 0  value={value_b(digits)}  collatz={orbit[0]}  B_digits={digits}  status=start",
    ]
    step = 0
    while digits != [1]:
        counts: dict[str, int] = {}
        new_digits, _ = macro_step(digits, counts)
        step += 1
        lines.append(
            f"step {step:3d}  value={value_b(new_digits):6d}  collatz={orbit[step]:6d}  "
            f"B_digits={new_digits}  rules={counts}"
        )
        digits = new_digits
    if step != len(orbit) - 1:
        raise AssertionError(f"trace step mismatch for {n}")
    lines.append("")
    lines.append(f"# normal form reached: digits={digits} value={value_b(digits)}")
    path.write_text("\n".join(lines) + "\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10_000,
                        help="test n in 1..limit-1 (default 10000, i.e. n < 10^4)")
    parser.add_argument("--out-dir", type=Path, default=Path("out/pilot-sat-1"))
    parser.add_argument("--trace-n", type=int, default=27,
                        help="also write a step-by-step trace for this n (default 27)")
    args = parser.parse_args(argv)

    if args.limit < 1:
        parser.error("--limit must be positive")
    out_dir = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    started = time.time()
    pair_checks = verify_pair_identities()
    if not pair_checks["all_equal"]:
        print("PAIR IDENTITY FAILURE", pair_checks, file=sys.stderr)
        return 2

    branch_checks = verify_branch_identities(args.limit)
    for key in ("b_roundtrip_failures", "even_branch_value_failures", "odd_branch_value_failures"):
        if branch_checks[key] != 0:
            print("BRANCH IDENTITY FAILURE", branch_checks, file=sys.stderr)
            return 2

    csv_path = out_dir / "rewriting_runs.csv"
    mismatches: list[dict] = []
    total_macro_steps = 0
    total_raw_uses = 0
    normal_form_reached = 0
    rule_totals = {rule_id: 0 for rule_id in RULE_IDS}
    max_steps = (-1, None)
    max_raw = (-1, None)
    max_len = (-1, None)
    max_n_by_word_len: dict[int, int] = {}

    with csv_path.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow([
            "n", "status", "collatz_steps", "macro_steps",
            "raw_rule_uses", "max_word_len",
        ])
        for n in range(1, args.limit):
            result = verify_one(n)
            writer.writerow([
                n,
                result["status"],
                result["collatz_steps"],
                result["macro_steps"],
                result["raw_rule_uses"],
                result["max_word_len"],
            ])
            if result["status"] != "ok":
                mismatches.append(result)
                if len(mismatches) >= 20:
                    break
                continue
            if result["macro_steps"] != result["collatz_steps"]:
                mismatches.append(result)
                if len(mismatches) >= 20:
                    break
                continue
            normal_form_reached += 1
            total_macro_steps += result["macro_steps"]
            total_raw_uses += result["raw_rule_uses"]
            for rule_id, count in result["rule_counts"].items():
                rule_totals[rule_id] = rule_totals.get(rule_id, 0) + count
            if result["macro_steps"] > max_steps[0]:
                max_steps = (result["macro_steps"], n)
            if result["raw_rule_uses"] > max_raw[0]:
                max_raw = (result["raw_rule_uses"], n)
            if result["max_word_len"] > max_len[0]:
                max_len = (result["max_word_len"], n)
            max_n_by_word_len[result["max_word_len"]] = max(
                max_n_by_word_len.get(result["max_word_len"], 0), n
            )

    elapsed = time.time() - started
    summary = {
        "paper": "arXiv:2105.14697 (Yolcu, Aaronson, Heule)",
        "paper_access": {
            "attempted": True,
            "result": "HTTP 403 from the sandbox network proxy for arXiv, "
                      "export.arxiv.org, r.jina.ai, Semantic Scholar and Google",
            "consequence": "rule table is a reconstruction from knowledge of the "
                           "mixed binary/ternary construction, not a verified transcription",
        },
        "n_range": f"1..{args.limit - 1}",
        "n_tested": args.limit - 1,
        "normal_form_reached": normal_form_reached,
        "mismatches": len(mismatches),
        "mismatch_details": mismatches[:20],
        "pair_identity_checks": pair_checks,
        "branch_identity_checks": branch_checks,
        "total_collatz_steps": total_macro_steps,
        "total_macro_steps": total_macro_steps,
        "total_raw_rule_uses": total_raw_uses,
        "max_collatz_steps": {"value": max_steps[0], "n": max_steps[1]},
        "max_macro_steps": {"value": max_steps[0], "n": max_steps[1]},
        "max_raw_rule_uses": {"value": max_raw[0], "n": max_raw[1]},
        "max_word_len_digits": {"value": max_len[0], "n": max_len[1]},
        "rule_totals": rule_totals,
        "elapsed_seconds": round(elapsed, 3),
        "python": sys.version.split()[0],
        "platform": sys.platform,
    }
    summary_path = out_dir / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")

    trace_path = out_dir / f"trace_n{args.trace_n}.txt"
    trace_one(args.trace_n, trace_path)

    print(json.dumps({
        "n_tested": summary["n_tested"],
        "normal_form_reached": summary["normal_form_reached"],
        "mismatches": summary["mismatches"],
        "total_macro_steps": summary["total_macro_steps"],
        "total_raw_rule_uses": summary["total_raw_rule_uses"],
        "max_macro_steps": summary["max_macro_steps"],
        "max_raw_rule_uses": summary["max_raw_rule_uses"],
        "max_word_len_digits": summary["max_word_len_digits"],
        "elapsed_seconds": summary["elapsed_seconds"],
        "pair_rules_all_equal": summary["pair_identity_checks"]["all_equal"],
        "branch_checks": {
            "b_roundtrip_failures": summary["branch_identity_checks"]["b_roundtrip_failures"],
            "even_branch_value_failures": summary["branch_identity_checks"]["even_branch_value_failures"],
            "odd_branch_value_failures": summary["branch_identity_checks"]["odd_branch_value_failures"],
        },
    }, indent=2))
    return 0 if not mismatches else 1


if __name__ == "__main__":
    raise SystemExit(main())
