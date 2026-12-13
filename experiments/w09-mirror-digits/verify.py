#!/usr/bin/env python3
"""Independent Python-integer checker for the w09 orbit enumerator.

Two modes:
  python3 verify.py --limit 200000 --out out_check
      Recompute every start n < limit from scratch in Python and compare every
      aggregate CSV produced by enumerate.js for that same range.
  python3 verify.py --samples-only out/small_orbit_samples.csv
      Recompute every row of the spot-check CSV (works for the full 10^7 run).

Python ints are arbitrary precision, so this is an independent exact-arithmetic
implementation.
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
from collections import Counter
from pathlib import Path

WORD_MASK = 0xFFFF


def step_plus(n: int):
    x = n
    step = 0
    minimum = x
    first_step = 0
    mask = 0
    appended = 0
    word_at_min = 0
    while x != 1:
        bit = x & 1
        mask = ((mask << 1) | bit) & WORD_MASK
        appended += 1
        x = (3 * x + 1) // 2 if bit else x // 2
        step += 1
        if x < minimum:
            minimum = x
            first_step = step
            word_at_min = mask
    return minimum, first_step, word_at_min, appended


def step_minus(n: int):
    x = n
    step = 0
    minimum = x
    first_step = 0
    mask = 0
    appended = 0
    word_at_min = 0
    while x not in (1, 5, 17):
        bit = x & 1
        mask = ((mask << 1) | bit) & WORD_MASK
        appended += 1
        x = (3 * x - 1) // 2 if bit else x // 2
        step += 1
        if x < minimum:
            minimum = x
            first_step = step
            word_at_min = mask
    basin = x
    assert minimum == basin, (n, minimum, basin)
    return minimum, first_step, word_at_min, appended, basin


def word_bits(mask: int) -> str:
    return format(mask, "016b")


def compute_aggregates(limit: int):
    min_counts = Counter()
    step_counts = Counter()
    parity_counts = Counter()
    no_word = Counter()
    basin_totals = Counter()

    for n in range(1, limit):
        m, t, wm, appended = step_plus(n)
        assert m == 1
        basin_totals[("plus", "1")] += 1
        min_counts[("plus", "1", m)] += 1
        step_counts[("plus", "1", m, t)] += 1
        if t >= 16:
            parity_counts[("plus", "1", wm)] += 1
        else:
            no_word[("plus", "1")] += 1

        m, t, wm, appended, basin = step_minus(n)
        b = str(basin)
        basin_totals[("minus", b)] += 1
        min_counts[("minus", b, m)] += 1
        step_counts[("minus", b, m, t)] += 1
        if t >= 16:
            parity_counts[("minus", b, wm)] += 1
        else:
            no_word[("minus", b)] += 1

    return min_counts, step_counts, parity_counts, no_word, basin_totals


def read_csv_rows(path: Path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def check_aggregates(outdir: Path, limit: int):
    expected_min, expected_steps, expected_parity, expected_no_word, expected_basins = compute_aggregates(limit)

    got_min = {}
    for r in read_csv_rows(outdir / "min_counts.csv"):
        got_min[(r["map"], r["basin"], int(r["min"]))] = int(r["count"])
    assert got_min == dict(expected_min), "min_counts mismatch"

    got_steps = {}
    for r in read_csv_rows(outdir / "min_step_counts.csv"):
        got_steps[(r["map"], r["basin"], int(r["min"]), int(r["first_step"]))] = int(r["count"])
    assert got_steps == dict(expected_steps), "min_step_counts mismatch"

    got_parity = {}
    for r in read_csv_rows(outdir / "parity16_counts.csv"):
        got_parity[(r["map"], r["basin"], int(r["word_hex"], 16))] = int(r["count"])
    assert got_parity == dict(expected_parity), "parity16_counts mismatch"

    got_support = {}
    for r in read_csv_rows(outdir / "parity16_support_summary.csv"):
        got_support[(r["map"], r["basin"])] = (
            int(r["starts_with_first_step_lt_16"]),
            int(r["starts_with_16bit_word"]),
            int(r["distinct_16bit_words"]),
        )
    expected_support = {}
    for key, total in expected_basins.items():
        nw = expected_no_word[key]
        words = [w for (m, b, w), c in expected_parity.items() if (m, b) == key and c]
        expected_support[key] = (nw, total - nw, len(words))
    assert got_support == expected_support, "parity16_support_summary mismatch"

    got_info = json.loads((outdir / "run_info.json").read_text())
    assert got_info["limit_exclusive"] == limit
    assert got_info["starts_n"] == limit - 1
    assert sum(expected_min.values()) == 2 * (limit - 1)

    print(f"PASS aggregates for all {limit - 1:,} starts under both maps")
    print(f"  min_counts rows:   {len(expected_min)}")
    print(f"  step_counts rows:  {len(expected_steps)}")
    print(f"  parity16 rows:     {len(expected_parity)}")
    print(f"  basins:            {dict(expected_basins)}")
    return expected_min, expected_steps, expected_parity, expected_no_word


def check_samples(sample_csv: Path):
    rows = read_csv_rows(sample_csv)
    if not rows:
        raise SystemExit("no sample rows")
    checked = 0
    for r in rows:
        n = int(r["n"])
        if r["map"] == "plus":
            m, t, wm, appended = step_plus(n)
            basin = "1"
        else:
            m, t, wm, appended, basin = step_minus(n)
        expected_word = word_bits(wm) if t >= 16 else ""
        got = (r["map"], r["basin"], int(r["min"]), int(r["first_step"]), r["word16"])
        exp = (r["map"], str(basin), m, t, expected_word)
        if got != exp:
            raise AssertionError(f"sample mismatch at n={n}: got {got}, expected {exp}")
        checked += 1
    print(f"PASS independent check of {checked:,} sampled trajectories from {sample_csv}")
    ns = [int(r["n"]) for r in rows]
    print(f"  sample n range: {min(ns):,} .. {max(ns):,}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, help="recompute and compare all n < limit")
    ap.add_argument("--out", type=Path, help="enumerator output directory for --limit mode")
    ap.add_argument("--samples-only", type=Path, help="check every row of this sample CSV")
    args = ap.parse_args()
    if args.samples_only:
        check_samples(args.samples_only)
    elif args.limit is not None and args.out is not None:
        check_aggregates(args.out, args.limit)
        sample_path = args.out / "small_orbit_samples.csv"
        if sample_path.exists():
            check_samples(sample_path)
    else:
        ap.error("use --limit/--out or --samples-only")


if __name__ == "__main__":
    main()
