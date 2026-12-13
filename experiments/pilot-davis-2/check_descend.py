#!/usr/bin/env python3
"""Independent check of Davis's claimed 3,870 / 4,096 count.

The checked object is the first K parity bits of the shortcut Collatz map

    T(n) = (3n+1)/2  if n is odd
    T(n) = n/2       if n is even

For a residue class r modulo 2^K, let its parity word be the first K
bits of T along any member of the class.  The class is counted as
"descending within K shortcut steps" when some prefix of length i <= K
has more odd bits a_i than the break-even value, i.e. 3^a_i < 2^i.
Equivalently (for n >= 2) some T^i(n) < n.

Everything here is exact integer arithmetic and uses only the Python
standard library.  Run from the repository root:

    python3 experiments/pilot-davis-2/check_descend.py

It writes out/pilot-davis-2/... (CSV, JSON, and a text log).
"""

from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path

K = 12
MOD = 1 << K
EXPECTED_DESCEND = 3870
OUT = Path("out/pilot-davis-2")
EXP = Path("experiments/pilot-davis-2")


def T(n: int) -> int:
    """One step of the shortcut Collatz map."""
    return (3 * n + 1) // 2 if n & 1 else n // 2


def parity_word(n: int, k: int) -> str:
    """First k parity bits (1 for odd, 0 for even) of the shortcut map."""
    bits = []
    x = n
    for _ in range(k):
        bits.append("1" if x & 1 else "0")
        x = T(x)
    return "".join(bits)


def prefix_forced_drop(n: int, k: int) -> tuple[bool, int | None, int]:
    """Apply the Terras prefix criterion to the first k shortcut steps.

    Returns (forced, first_step, odd_count_at_first_step).  The odd count
    a_i uses the parity bits t_0,...,t_{i-1}.  Since T^i(n) is affine in n
    and the inequality is independent of the additive constant, this is
    equivalent to checking a concrete n in the residue class.  We use the
    representative only to obtain the parity word.
    """
    x = n
    a = 0
    for i in range(1, k + 1):
        if x & 1:
            a += 1
        x = T(x)
        if 3**a < 1 << i:
            return True, i, a
    return False, None, a


def direct_drop(n: int, k: int) -> tuple[bool, int | None]:
    """Directly iterate T up to k times and test whether T^i(n) < n."""
    x = n
    orig = n
    for i in range(1, k + 1):
        x = T(x)
        if x < orig:
            return True, i
    return False, None


def survivor_count_dp(k: int) -> int:
    """Independent recurrence over survivor parity prefixes.

    Counts words w in {0,1}^k such that 3^a_i >= 2^i for every prefix i,
    where a_i is the number of 1s in the first i bits.
    """
    counts = {0: 1}  # odd-bit count -> number of surviving prefixes
    for i in range(1, k + 1):
        nxt: dict[int, int] = {}
        for a, c in counts.items():
            # next parity bit 0
            if 3**a >= 1 << i:
                nxt[a] = nxt.get(a, 0) + c
            # next parity bit 1
            if 3 ** (a + 1) >= 1 << i:
                nxt[a + 1] = nxt.get(a + 1, 0) + c
        counts = nxt
    return sum(counts.values())


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)

    rows = []
    words = set()
    rep_offsets = [0, 1, 2, 3, 123456789]
    invariance_violations = 0

    for r in range(MOD):
        rep = MOD + r
        word = parity_word(rep, K)
        words.add(word)
        forced, forced_step, forced_a = prefix_forced_drop(rep, K)
        actual, actual_step = direct_drop(rep, K)

        offset_results = []
        for off in rep_offsets:
            n = (off + 1) * MOD + r
            drop, _ = direct_drop(n, K)
            offset_results.append(drop)
        rep_invariant = len(set(offset_results)) == 1
        if not rep_invariant:
            invariance_violations += 1

        rows.append(
            {
                "r": r,
                "representative_n": rep,
                "parity_word_12": word,
                "prefix_criterion_drop": int(forced),
                "prefix_first_step": "" if forced_step is None else forced_step,
                "prefix_odd_count": forced_a,
                "direct_orbit_drop": int(actual),
                "direct_first_step": "" if actual_step is None else actual_step,
                "offset_results_match": int(rep_invariant),
                "large_rep_n": 2**100 + r,
            }
        )

    with (OUT / "classes_mod_4096.csv").open("w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    # Counts for every shorter class size, as a sanity cross-check against
    # the Terras table already present in experiments/pilot-2adic-3/.
    table = []
    for k in range(1, K + 1):
        m = 1 << k
        prefix_count = 0
        direct_count = 0
        mismatch = 0
        for r in range(m):
            rep = m + r
            forced, _, _ = prefix_forced_drop(rep, k)
            actual, _ = direct_drop(rep, k)
            prefix_count += int(forced)
            direct_count += int(actual)
            mismatch += int(forced != actual)
        table.append(
            {
                "k": k,
                "classes": m,
                "prefix_criterion_descend": prefix_count,
                "direct_orbit_descend": direct_count,
                "survivors": m - prefix_count,
                "descend_fraction": f"{prefix_count / m:.17g}",
                "mismatches": mismatch,
            }
        )

    with (OUT / "k_table_1_to_12.csv").open("w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(table[0].keys()))
        writer.writeheader()
        writer.writerows(table)

    # Whole contiguous block: representatives MOD, ..., 2*MOD-1.
    contiguous_descend = 0
    contiguous_survivors = 0
    for n in range(MOD, 2 * MOD):
        drop, _ = direct_drop(n, K)
        if drop:
            contiguous_descend += 1
        else:
            contiguous_survivors += 1

    # Very large representatives: n = 2^100 + r is congruent to r mod 2^12.
    large_descend = 0
    for r in range(MOD):
        drop, _ = direct_drop(2**100 + r, K)
        large_descend += int(drop)

    prefix_descend = sum(row["prefix_criterion_drop"] for row in rows)
    direct_descend = sum(row["direct_orbit_drop"] for row in rows)
    criterion_mismatches = sum(
        row["prefix_criterion_drop"] != row["direct_orbit_drop"] for row in rows
    )
    dp_survivors = survivor_count_dp(K)

    summary = {
        "definition": {
            "map": "shortcut Collatz T(n)=(3n+1)//2 if odd else n//2",
            "descend": "some i in 1..12 has T^i(n) < n",
            "equivalent_prefix_rule": "some i in 1..12 has 3^{a_i} < 2^i for the first i parity bits",
            "class_count": MOD,
            "steps": K,
        },
        "prefix_criterion_descend": prefix_descend,
        "direct_orbit_descend_one_rep_per_class": direct_descend,
        "criterion_vs_direct_mismatches": criterion_mismatches,
        "survivors_prefix_criterion": MOD - prefix_descend,
        "survivors_recurrence_dp": dp_survivors,
        "descend_fraction": f"{prefix_descend / MOD:.17g}",
        "contiguous_range_descend": contiguous_descend,
        "contiguous_range_survivors": contiguous_survivors,
        "large_representative_descend": large_descend,
        "num_distinct_parity_words": len(words),
        "expected_parity_words": MOD,
        "representative_invariance_violations": invariance_violations,
        "expected_davis_count": EXPECTED_DESCEND,
        "difference_vs_expected": prefix_descend - EXPECTED_DESCEND,
        "agreement": prefix_descend == EXPECTED_DESCEND,
    }

    (OUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")

    lines = [
        "independent check: Davis 3,870 / 4,096 residue classes mod 2^12 descend in <=12 shortcut steps",
        "",
        f"classes checked                         : {MOD}",
        f"prefix-criterion descend count          : {prefix_descend}",
        f"direct-orbit descend count (one rep)    : {direct_descend}",
        f"criterion vs direct mismatches          : {criterion_mismatches}",
        f"survivors (prefix criterion)            : {MOD - prefix_descend}",
        f"survivors (independent recurrence DP)   : {dp_survivors}",
        f"descend fraction                        : {prefix_descend / MOD:.17g}",
        f"contiguous range [4096,8191] descend    : {contiguous_descend}",
        f"large representatives 2^100+r descend   : {large_descend}",
        f"distinct parity words                   : {len(words)} of {MOD}",
        f"representative invariance violations    : {invariance_violations}",
        f"expected count from task                : {EXPECTED_DESCEND}",
        f"difference (ours minus expected)        : {prefix_descend - EXPECTED_DESCEND}",
        f"agreement                               : {prefix_descend == EXPECTED_DESCEND}",
        "",
        "k   classes  prefix-descend  direct-descend  survivors  mismatches",
    ]
    for row in table:
        lines.append(
            f"{row['k']:>2}  {row['classes']:>7}  {row['prefix_criterion_descend']:>13}"
            f"  {row['direct_orbit_descend']:>14}  {row['survivors']:>9}"
            f"  {row['mismatches']:>10}"
        )
    log = "\n".join(lines) + "\n"
    (OUT / "check.log").write_text(log)
    print(log, end="")

    # Simple provenance hashes for the generated artefacts.
    for path in [OUT / "classes_mod_4096.csv", OUT / "k_table_1_to_12.csv",
                 OUT / "summary.json", OUT / "check.log"]:
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        print(f"sha256  {digest}  {path}")


if __name__ == "__main__":
    main()
