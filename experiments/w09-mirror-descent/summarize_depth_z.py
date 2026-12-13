#!/usr/bin/env python3
"""Summarize the per-depth observed-vs-exact z tests.

Reads out/w09-mirror-descent/basin_depth_counts.tsv (written by
analyze_census.py) and writes out/w09-mirror-descent/depth_z_summary.txt.
"""
import csv
import os
from statistics import NormalDist

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")
SRC = os.path.join(OUT, "basin_depth_counts.tsv")
DST = os.path.join(OUT, "depth_z_summary.txt")


def main():
    rows = list(csv.DictReader(open(SRC), delimiter="\t"))
    tests = len(rows)
    zs = [float(r["z"]) for r in rows]
    lines = [
        f"source={SRC}",
        f"per_depth_tests={tests}",
        f"max_abs_z={max(abs(z) for z in zs):.6f}",
    ]
    for threshold in (2.0, 2.5, 3.0):
        hits = [r for r in rows if abs(float(r["z"])) > threshold]
        lines.append(f"tests_abs_z_gt_{threshold:g}={len(hits)}")
        for r in sorted(hits, key=lambda x: -abs(float(x["z"]))):
            lines.append(
                "  sign={sign} basin={basin} filter={filter} depth={depth} "
                "z={z} observed={observed} expected={expected}".format(**r)
            )
    threshold_z = NormalDist().inv_cdf(1 - 0.025 / tests)
    lines.append(
        "bonferroni_abs_z_threshold_for_family_"
        f"{tests}_at_alpha_0.05={threshold_z:.6f}"
    )
    with open(DST, "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
    print("wrote", DST)


if __name__ == "__main__":
    main()
