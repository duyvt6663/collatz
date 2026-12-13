#!/usr/bin/env python3
"""Slow, cache-free sampler for the first part of E01.

For every n <= limit it follows the complete orbit to 1 with no memoisation and
emits strict delay/peak records exactly as E01 does.  Comparing its output with
the matching prefix of tools/records-1e7.tsv is an algorithm-independent check
(on a smaller range) that the record ordering and semantics are right.

Usage: python3 naive_prefix_check.py --limit 200000 --compare tools/records-1e7.tsv
"""
from __future__ import annotations

import argparse
import time
from pathlib import Path


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=200_000)
    ap.add_argument("--compare", type=Path, required=True)
    args = ap.parse_args()

    t0 = time.perf_counter()
    best_delay = 0
    best_peak = 0
    generated: list[str] = []
    for n in range(1, args.limit + 1):
        x = n
        steps = 0
        peak = n
        while x != 1:
            x = 3 * x + 1 if x & 1 else x >> 1
            if x > peak:
                peak = x
            steps += 1
        if steps > best_delay:
            generated.append(f"delay\t{n}\t{steps}")
            best_delay = steps
        if peak > best_peak:
            generated.append(f"peak\t{n}\t{peak}")
            best_peak = peak
    elapsed = time.perf_counter() - t0

    reference = [line.rstrip("\n") for line in args.compare.read_text().splitlines()[1:]]
    prefix = reference[:len(generated)]
    ok = generated == prefix
    print(f"limit={args.limit}")
    print(f"naive_record_lines={len(generated)}")
    print(f"reference_prefix_lines_compared={len(prefix)}")
    print(f"prefix_equal={str(ok).lower()}")
    print(f"seconds={elapsed:.3f}")
    if not ok:
        for i, (a, b) in enumerate(zip(generated, prefix), 1):
            if a != b:
                print(f"first_difference_line={i} naive={a!r} reference={b!r}")
                break
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
