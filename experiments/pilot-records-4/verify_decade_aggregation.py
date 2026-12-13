#!/usr/bin/env python3
"""Check that the decade table adds back up to the overall row.

Usage:
  python3 verify_decade_aggregation.py out/overall_N100000000.csv out/by_decade_N100000000.csv

The by-decade table is produced by collatz_stats.js.  This script only checks
arithmetic consistency between the two CSV files; it does not recompute tau.
"""
import csv
import math
import sys


def main(overall_path: str, decade_path: str) -> int:
    with open(overall_path, newline="") as f:
        overall = next(csv.DictReader(f))
    with open(decade_path, newline="") as f:
        rows = list(csv.DictReader(f))

    total = int(overall["count"])
    checks = []
    checks.append(("decade_count_sum", sum(int(r["count"]) for r in rows), total))
    checks.append(("decade_within_sum", sum(int(r["within_1046ln"]) for r in rows),
                   int(overall["within_1046ln"])))
    checks.append(("decade_odd_count_sum", sum(int(r["odd_count"]) for r in rows),
                   int(overall["odd_count"])))
    checks.append(("decade_odd_within_sum", sum(int(r["odd_within_1046ln"]) for r in rows),
                   int(overall["odd_within_1046ln"])))

    max_mean_diff = 0.0
    max_sd_diff = 0.0
    for mean_col, sd_col in (("mean_steps_over_ln", "sd_steps_over_ln"),
                             ("mean_z", "sd_z")):
        weighted_mean = sum(int(r["count"]) * float(r[mean_col]) for r in rows) / total
        mean_diff = abs(weighted_mean - float(overall[mean_col]))
        max_mean_diff = max(max_mean_diff, mean_diff)
        # Reconstruct the second raw moment from each decade's mean and
        # population SD, then convert back to a population SD.
        second_moment = sum(
            int(r["count"]) * (float(r[sd_col]) ** 2 + float(r[mean_col]) ** 2)
            for r in rows
        ) / total
        reconstructed_sd = math.sqrt(max(0.0, second_moment - float(overall[mean_col]) ** 2))
        max_sd_diff = max(max_sd_diff, abs(reconstructed_sd - float(overall[sd_col])))

    ok = all(a == b for _, a, b in checks) and max_mean_diff < 1e-12 and max_sd_diff < 1e-12
    for name, got, want in checks:
        print(f"{name}: got={got} expected={want} {'OK' if got == want else 'FAIL'}")
    print(f"max_abs_weighted_mean_diff={max_mean_diff:.3e}")
    print(f"max_abs_reconstructed_sd_diff={max_sd_diff:.3e}")
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        raise SystemExit(2)
    raise SystemExit(main(sys.argv[1], sys.argv[2]))
