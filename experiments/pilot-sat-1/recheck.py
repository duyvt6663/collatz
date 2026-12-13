#!/usr/bin/env python3
"""Independent re-check of the pilot-sat-1 run artifacts.

This script intentionally does not import the simulator.  It recomputes:
  * every Collatz step count independently,
  * every row of rewriting_runs.csv (status and step equality),
  * each individual one-step rewrite from each ordinary Collatz orbit value,
  * the six pair-value identities using direct integer arithmetic.

Run:
    python3 experiments/pilot-sat-1/recheck.py out/pilot-sat-1
"""
from __future__ import annotations

import csv
import json
import sys
from pathlib import Path

PAIR = {
    (0, 0): (0, 0),
    (0, 1): (1, 1),
    (1, 0): (1, 0),
    (1, 1): (0, 2),
    (2, 0): (0, 1),
    (2, 1): (1, 2),
}


def encode_b(n: int) -> list[int]:
    """Generic mixed-radix encoding, bases 2,3,2,3,..., least-significant first."""
    if n < 1:
        raise ValueError(n)
    out: list[int] = []
    i = 0
    while n:
        base = 2 if i % 2 == 0 else 3
        out.append(n % base)
        n //= base
        i += 1
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def decode_b(ds: list[int]) -> int:
    value = 0
    place = 1
    for i, d in enumerate(ds):
        base = 2 if i % 2 == 0 else 3
        if not 0 <= d < base:
            raise AssertionError((ds, i, d))
        value += d * place
        place *= base
    return value


def collatz(n: int) -> int:
    return n // 2 if n % 2 == 0 else 3 * n + 1


def one_rewrite_from_value(n: int) -> list[int]:
    """Independent one-step T-pair conversion from the encoded value n."""
    ds = encode_b(n)
    t = ds[1:] if ds[0] == 0 else [1] + ds
    if len(t) % 2:
        t = t + [0]
    out: list[int] = []
    for i in range(0, len(t), 2):
        pair = (t[i], t[i + 1])
        if pair not in PAIR:
            raise AssertionError(("missing pair", n, pair))
        out.extend(PAIR[pair])
    while out and out[-1] == 0:
        out.pop()
    if not out:
        out = [0]
    return out


def main(argv: list[str]) -> int:
    out_dir = Path(argv[1]) if len(argv) > 1 else Path("out/pilot-sat-1")
    csv_path = out_dir / "rewriting_runs.csv"
    summary_path = out_dir / "summary.json"

    pair_ok = all(a + 3 * b == c + 2 * d for (a, b), (c, d) in PAIR.items())
    one_step_checks = 0
    one_step_failures: list[str] = []
    step_count_checks = 0
    step_count_failures: list[str] = []

    # Check every individual rewrite on every Collatz-orbit value for n < 10^4.
    for n in range(1, 10_000):
        m = n
        while m != 1:
            got = one_rewrite_from_value(m)
            expected = collatz(m)
            one_step_checks += 1
            if decode_b(got) != expected:
                one_step_failures.append(f"n={n},m={m},got={decode_b(got)},expected={expected}")
                break
            m = expected

    rows = list(csv.DictReader(csv_path.open()))
    expected_ns = list(range(1, 10_000))
    if [int(r["n"]) for r in rows] != expected_ns:
        step_count_failures.append("CSV n column is not exactly 1..9999")
    for row in rows:
        step_count_checks += 1
        n = int(row["n"])
        steps = 0
        m = n
        while m != 1:
            m = collatz(m)
            steps += 1
        if row["status"] != "ok":
            step_count_failures.append(f"n={n} status={row['status']}")
        if int(row["collatz_steps"]) != steps or int(row["macro_steps"]) != steps:
            step_count_failures.append(
                f"n={n} csv_steps=({row['collatz_steps']},{row['macro_steps']}) recomputed={steps}"
            )

    summary = json.loads(summary_path.read_text())
    expected_totals = {
        "n_tested": 9999,
        "normal_form_reached": 9999,
        "mismatches": 0,
        "total_macro_steps": sum(int(r["macro_steps"]) for r in rows),
        "total_raw_rule_uses": sum(int(r["raw_rule_uses"]) for r in rows),
    }
    artifact_failures = []
    for key, expected in expected_totals.items():
        if summary.get(key) != expected:
            artifact_failures.append(f"{key}: summary={summary.get(key)!r} recomputed={expected!r}")

    result = {
        "RECHECK_PASS": (
            pair_ok
            and not one_step_failures
            and not step_count_failures
            and not artifact_failures
        ),
        "pair_identity_checks": len(PAIR),
        "pair_identity_failures": 0 if pair_ok else 1,
        "one_step_checks": one_step_checks,
        "one_step_failures": len(one_step_failures),
        "one_step_failure_examples": one_step_failures[:5],
        "csv_rows_checked": step_count_checks,
        "step_count_failures": len(step_count_failures),
        "step_count_failure_examples": step_count_failures[:5],
        "artifact_failures": artifact_failures,
        "recomputed_totals": expected_totals,
    }
    print(json.dumps(result, indent=2))
    return 0 if result["RECHECK_PASS"] else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
