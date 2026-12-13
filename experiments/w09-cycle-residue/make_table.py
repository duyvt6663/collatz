#!/usr/bin/env python3
"""Merge the per-run JSON files from out/ into a table for the member."""
from __future__ import annotations

import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"


def main() -> None:
    rows = []
    for path in sorted(OUT.glob("k*.json")):
        data = json.loads(path.read_text())
        rows.append({
            "k": data["k"],
            "tracking": data["tracking"],
            "deficit": data["deficit"],
            "retained_paths": data["retained_paths"],
            "U_lower_bound": data["U_lower_bound"],
            "c(k)": data["c"],
            "below_4000": data["below_4000"],
            "below_2075": data["below_success_2075"],
            "elapsed_seconds": f"{data['elapsed_seconds']:.6f}",
            "peak_rss_kb": data["peak_rss_kb"],
            "matches_published_deficit": data["review_deficit_match"],
            "terminal_histogram_matches_baseline": data["all_terminal_state_histograms_match_baseline"],
            "json": path.name,
        })
    rows.sort(key=lambda r: r["k"])
    if not rows:
        raise SystemExit("no out/k*.json files found")
    fields = list(rows[0].keys())
    with (OUT / "c_table.csv").open("w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)

    lines = [
        "| k | tracking | deficit | retained paths | c(k) | run time (s) | peak RSS (KiB) | matches 565835263630 | state histograms match |",
        "|---:|:---:|---:|---:|---:|---:|---:|:---:|:---:|",
    ]
    for r in rows:
        label = "off (baseline)" if r["k"] == 0 else f"on, k={r['k']}"
        lines.append(
            f"| {r['k']} | {label} | {r['deficit']} | {r['retained_paths']} | "
            f"{r['c(k)']} | {r['elapsed_seconds']} | {r['peak_rss_kb']} | "
            f"{r['matches_published_deficit']} | "
            f"{r['terminal_histogram_matches_baseline']} |"
        )
    (OUT / "c_table.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
