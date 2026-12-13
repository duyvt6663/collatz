#!/usr/bin/env python3
"""Independent reconstruction check for Terras parity vectors (shortcut map).

The main verifier enumerate_residues -> vector counts.  This script goes the
other way: given an arbitrary parity vector p_0..p_{k-1}, it reconstructs the
unique residue modulo 2^k by the affine form

    T1^i(n) = (a_i n + b_i) / 2^i,

where a_i, b_i are updated from the chosen parity bits.  At step i, writing
n = r_i + c*2^i gives T1^i(n) = a_i*c + q_i with q_i integer and a_i odd, so
c is forced by p_i = (q_i + c) mod 2.  Thus the decoder never calls the main
parity_code routine.

For each k, decode all 2^k vectors and require:
  * decoded residues are exactly 0..2^k-1 with no repeats;
  * decoding and then forward-computing the first k shortcut parities
    returns the original vector.

Usage:
    python3 verify_by_decoding.py [MAX_K] > decoding_results.csv 2> decoding_run.log
"""
from __future__ import annotations

import csv
import platform
import sys
import time


def decode_vector(bits: int, k: int) -> int:
    """Return the unique residue modulo 2^k with the given parity vector."""
    r = 0
    a = 1
    b = 0
    for i in range(k):
        # r is the already-determined residue modulo 2^i.
        q = (a * r + b) // (1 << i)
        c = ((bits >> i) & 1) ^ (q & 1)
        if c:
            r += 1 << i
        if (bits >> i) & 1:
            a = 3 * a
            b = 3 * b + (1 << i)
    return r


def forward_vector(n: int, k: int) -> int:
    """Forward parity vector, used only to validate decoder output."""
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
    if max_k < 1:
        raise SystemExit("MAX_K must be at least 1")

    def log(message: str = "") -> None:
        print(message, file=sys.stderr)

    started = time.perf_counter()
    rows = []
    log(f"command: {' '.join(sys.argv)}")
    log(f"max_k: {max_k}")
    log(f"python: {platform.python_version()} ({sys.executable})")
    log(f"platform: {platform.platform()}")
    log("independent decoder: affine branch reconstruction; no forward counts")
    log("")

    for k in range(1, max_k + 1):
        t0 = time.perf_counter()
        seen = bytearray(1 << k)
        duplicates = 0
        forward_mismatches = 0
        first_duplicate = None
        first_forward_mismatch = None
        for bits in range(1 << k):
            r = decode_vector(bits, k)
            if seen[r]:
                duplicates += 1
                if first_duplicate is None:
                    first_duplicate = (bits, r)
            seen[r] = 1
            if forward_vector(r, k) != bits:
                forward_mismatches += 1
                if first_forward_mismatch is None:
                    first_forward_mismatch = (bits, r)
        missing = seen.count(0)
        elapsed = time.perf_counter() - t0
        row = {
            "k": k,
            "vectors_decoded": 1 << k,
            "distinct_residues": (1 << k) - duplicates,
            "missing_residues": missing,
            "duplicate_residues": duplicates,
            "forward_vector_mismatches": forward_mismatches,
            "first_duplicate_vector_residue": "" if first_duplicate is None else f"{first_duplicate[0]}:{first_duplicate[1]}",
            "first_forward_mismatch_vector_residue": "" if first_forward_mismatch is None else f"{first_forward_mismatch[0]}:{first_forward_mismatch[1]}",
            "seconds": f"{elapsed:.6f}",
        }
        rows.append(row)
        ok = duplicates == 0 and missing == 0 and forward_mismatches == 0
        log(
            f"k={k:2d} vectors={1 << k:7d} distinct={row['distinct_residues']:7d} "
            f"missing={missing} duplicates={duplicates} "
            f"forward_mismatches={forward_mismatches} seconds={elapsed:.3f} PASS={ok}"
        )

    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0].keys()))
    writer.writeheader()
    for row in rows:
        writer.writerow(row)

    all_pass = all(
        r["duplicate_residues"] == 0
        and r["missing_residues"] == 0
        and r["forward_vector_mismatches"] == 0
        for r in rows
    )
    total = time.perf_counter() - started
    log(f"ALL_PASS={all_pass}")
    log(f"total_seconds={total:.6f}")
    log(f"rows={len(rows)}")
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
