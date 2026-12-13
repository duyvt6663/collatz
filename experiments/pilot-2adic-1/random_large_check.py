#!/usr/bin/env python3
"""Randomized stress test of residue-class dependence for large starts.

For k = 1..MAX_K, draw SAMPLES deterministic random n of 64 and 256 bits and
check that the first k shortcut-map parities of n equal those of n mod 2^k.
This is supplementary sampling only; the exhaustive checks live in
verify_parity_vectors.py and verify_by_decoding.py.

Usage:
    python3 random_large_check.py [MAX_K] [SAMPLES] \
        > random_large_results.csv 2> random_large_run.log
"""
from __future__ import annotations

import csv
import platform
import random
import sys
import time


def parity_code(n: int, k: int) -> int:
    bits = 0
    x = n
    for i in range(k):
        if x & 1:
            bits |= 1 << i
            x = (3 * x + 1) >> 1
        else:
            x >>= 1
    return bits


def main() -> int:
    max_k = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 10000
    if max_k < 1 or samples < 1:
        raise SystemExit("MAX_K and SAMPLES must be positive")

    def log(message: str = "") -> None:
        print(message, file=sys.stderr)

    rng = random.Random(20261213)
    started = time.perf_counter()
    rows = []
    log(f"command: {' '.join(sys.argv)}")
    log(f"max_k: {max_k}")
    log(f"samples per bit-length per k: {samples}")
    log(f"bit lengths: 64 and 256")
    log(f"seed: 20261213")
    log(f"python: {platform.python_version()} ({sys.executable})")
    log(f"platform: {platform.platform()}")
    log("")

    for k in range(1, max_k + 1):
        modulus = 1 << k
        t0 = time.perf_counter()
        checks = 0
        mismatches = 0
        first_mismatch = None
        for bit_length in (64, 256):
            for _ in range(samples):
                n = rng.getrandbits(bit_length)
                checks += 1
                if parity_code(n, k) != parity_code(n % modulus, k):
                    mismatches += 1
                    if first_mismatch is None:
                        first_mismatch = (bit_length, n)
        elapsed = time.perf_counter() - t0
        row = {
            "k": k,
            "bit_lengths": "64;256",
            "samples_per_bit_length": samples,
            "checks": checks,
            "mismatches": mismatches,
            "first_mismatch_bit_length_n": "" if first_mismatch is None else f"{first_mismatch[0]}:{first_mismatch[1]}",
            "seconds": f"{elapsed:.6f}",
        }
        rows.append(row)
        ok = mismatches == 0
        log(
            f"k={k:2d} checks={checks:6d} mismatches={mismatches} "
            f"seconds={elapsed:.3f} PASS={ok}"
        )

    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0].keys()))
    writer.writeheader()
    for row in rows:
        writer.writerow(row)

    all_pass = all(r["mismatches"] == 0 for r in rows)
    total = time.perf_counter() - started
    log(f"ALL_PASS={all_pass}")
    log(f"total_checks={sum(r['checks'] for r in rows)}")
    log(f"total_mismatches={sum(r['mismatches'] for r in rows)}")
    log(f"total_seconds={total:.6f}")
    log(f"rows={len(rows)}")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
