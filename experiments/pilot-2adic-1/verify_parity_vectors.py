#!/usr/bin/env python3
"""Exhaustive finite check of Terras parity vectors for the shortcut map.

Map (project glossary K02):
    T1(n) = n/2       if n is even
    T1(n) = (3n+1)/2  if n is odd

For each k = 1..MAX_K:
  (A) enumerate every residue r modulo 2^k, compute
      (r mod 2, T1(r) mod 2, ..., T1^(k-1)(r) mod 2), and count vectors.
      The expected property is that all 2^k vectors occur exactly once.
  (B) for every residue class modulo 2^k, compare the vector computed from
      r with those computed from r + t*2^k, for t = 1..EXTRA_REPS.  This is
      a finite test of the claimed residue-class independence on several
      distinct representatives of every class.

The script uses exact Python integers (no fixed-width arithmetic).  Diagnostics
go to stderr; stdout contains only the CSV table.

Usage:
    python3 verify_parity_vectors.py [MAX_K] [EXTRA_REPS] \
        > parity_vectors.csv 2> run.log

Exit status is 0 iff every check passes.
"""
from __future__ import annotations

import csv
import platform
import sys
import time


def parity_code(n: int, k: int) -> int:
    """First k shortcut-map parities packed little-endian into an int.

    Bit i is the parity of T1^i(n).  n must be nonnegative.
    """
    code = 0
    x = n
    for i in range(k):
        if x & 1:
            code |= 1 << i
            x = (3 * x + 1) >> 1
        else:
            x >>= 1
    return code


def main() -> int:
    max_k = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    extra_reps = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    if max_k < 1:
        raise SystemExit("MAX_K must be at least 1")
    if extra_reps < 1:
        raise SystemExit("EXTRA_REPS must be at least 1")

    def log(message: str = "") -> None:
        print(message, file=sys.stderr)

    started = time.perf_counter()
    rows = []

    log(f"command: {' '.join(sys.argv)}")
    log(f"max_k: {max_k}")
    log(f"extra representatives per residue class: {extra_reps}")
    log(f"python: {platform.python_version()} ({sys.executable})")
    log(f"platform: {platform.platform()}")
    log("map: T1(n)=n/2 if even, (3n+1)/2 if odd")
    log("vector bits: bit 0 = n mod 2, bit i = T1^i(n) mod 2")
    log("")

    for k in range(1, max_k + 1):
        modulus = 1 << k
        expected = modulus

        # (A) Exhaustive vector counts over all residues 0..2^k-1.
        t0 = time.perf_counter()
        counts = [0] * expected
        for r in range(expected):
            counts[parity_code(r, k)] += 1
        uniqueness_seconds = time.perf_counter() - t0

        observed = sum(1 for c in counts if c > 0)
        missing = sum(1 for c in counts if c == 0)
        not_exactly_once = sum(1 for c in counts if c != 1)
        min_count = min(counts) if counts else 0
        max_count = max(counts) if counts else 0

        # (B) Compare several representatives of every residue class.
        t0 = time.perf_counter()
        matches = 0
        mismatches = 0
        first_mismatch = None
        for r in range(expected):
            base = parity_code(r, k)
            for t in range(1, extra_reps + 1):
                if parity_code(r + t * modulus, k) == base:
                    matches += 1
                else:
                    mismatches += 1
                    if first_mismatch is None:
                        first_mismatch = (r, t)
        dependence_seconds = time.perf_counter() - t0

        dependence_checks = expected * extra_reps
        row = {
            "k": k,
            "modulus": modulus,
            "residues_checked": expected,
            "vectors_expected": expected,
            "vectors_observed": observed,
            "vectors_missing": missing,
            "vectors_not_exactly_once": not_exactly_once,
            "min_vector_count": min_count,
            "max_vector_count": max_count,
            "representatives_per_class": extra_reps + 1,
            "dependence_checks": dependence_checks,
            "dependence_matches": matches,
            "dependence_mismatches": mismatches,
            "first_dependence_mismatch": "" if first_mismatch is None else f"{first_mismatch[0]}+{first_mismatch[1]}*2^{k}",
            "uniqueness_seconds": f"{uniqueness_seconds:.6f}",
            "dependence_seconds": f"{dependence_seconds:.6f}",
        }
        rows.append(row)

        ok = (
            observed == expected
            and missing == 0
            and not_exactly_once == 0
            and min_count == 1
            and max_count == 1
            and mismatches == 0
        )
        log(
            f"k={k:2d} residues={expected:7d} observed={observed:7d} "
            f"missing={missing} not_once={not_exactly_once} "
            f"counts=[{min_count},{max_count}] "
            f"dep_checks={dependence_checks:8d} dep_mismatches={mismatches} "
            f"unique_s={uniqueness_seconds:.3f} dep_s={dependence_seconds:.3f} "
            f"PASS={ok}"
        )

    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0].keys()))
    writer.writeheader()
    for row in rows:
        writer.writerow(row)

    elapsed = time.perf_counter() - started
    all_pass = all(
        r["vectors_observed"] == r["vectors_expected"]
        and r["vectors_missing"] == 0
        and r["vectors_not_exactly_once"] == 0
        and r["min_vector_count"] == 1
        and r["max_vector_count"] == 1
        and r["dependence_mismatches"] == 0
        for r in rows
    )
    log(f"ALL_PASS={all_pass}")
    log(f"total_seconds={elapsed:.6f}")
    log(f"rows={len(rows)}")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
