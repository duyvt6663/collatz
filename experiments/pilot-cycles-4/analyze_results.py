#!/usr/bin/env python3
"""Summarise the pilot-cycles-4 cycle table and draw a compact SVG chart."""

from __future__ import annotations

import csv
import json
import statistics
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"


def read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def main() -> int:
    cycles = read_csv(OUT / "cycles.csv")
    metadata = json.loads((OUT / "results.json").read_text())
    results = metadata["results"]
    ks = [r["k"] for r in results]
    by_k = {r["k"]: r for r in results}

    total_cycles = len(cycles)
    total_starts_scanned = sum(r["starts_scanned"] for r in results)
    outside_limit_cycles = [
        c for r in results for c in r["cycles"]
        if c["max_element"] >= metadata["limit_exclusive"]
    ]
    counts = {r["k"]: r["num_cycles"] for r in results}
    non_k1_counts = [counts[k] for k in ks if k != 1]
    extra_by_k = {k: counts[k] - 1 for k in ks}
    total_extras = sum(extra_by_k.values())

    max_cycles_k = max(ks, key=lambda k: counts[k])
    max_period_cycle = max(
        (c for r in results for c in r["cycles"]), key=lambda c: c["period"]
    )
    max_element_cycle = max(
        (c for r in results for c in r["cycles"]), key=lambda c: c["max_element"]
    )
    largest_minimum = max(
        (c for r in results for c in r["cycles"]), key=lambda c: c["min_element"]
    )
    min_1_ks = [k for k in ks if any(c["min_element"] == 1 for c in by_k[k]["cycles"])]

    # Every map has the exact 2-cycle k -> 2k -> k.  If min_element == k the
    # listed cycle must be that trivial one (verified by verify_cycles.py).
    for k in ks:
        trivial = [c for c in by_k[k]["cycles"] if c["min_element"] == k]
        if len(trivial) != 1:
            raise AssertionError(f"expected exactly one trivial (k,2k) cycle for k={k}")
        if trivial[0]["cycle"] != [k, 2 * k]:
            raise AssertionError(f"cycle with min k is not (k,2k) for k={k}")

    lines: list[str] = []
    add = lines.append
    add("PILOT-CYCLES-4 ANALYSIS")
    add("source files: out/results.json, out/cycles.csv")
    add("")
    add(f"k_values_tested={len(ks)}")
    add(f"k_values={','.join(str(k) for k in ks)}")
    add(f"limit_exclusive={metadata['limit_exclusive']}")
    add(f"total_start_values_scanned={total_starts_scanned}")
    add(f"total_cycles={total_cycles}")
    add(f"trivial_(k,2k)_cycles={len(ks)}")
    add(f"extra_cycles_beyond_(k,2k)={total_extras}")
    add("")
    add("k=1")
    add(f"  num_cycles={counts[1]}")
    add(f"  cycle_minima={by_k[1]['cycle_minima']}")
    add(f"  cycle={by_k[1]['cycles'][0]['cycle']}")
    add(f"  period={by_k[1]['cycles'][0]['period']}")
    add("")
    add("other_k_values")
    add(f"  count={len(non_k1_counts)}")
    add(f"  total_cycles={sum(non_k1_counts)}")
    add(f"  mean_cycles={sum(non_k1_counts) / len(non_k1_counts):.6f}")
    add(f"  median_cycles={statistics.median(non_k1_counts):.6f}")
    add(f"  min_cycles={min(non_k1_counts)}")
    add(f"  max_cycles={max(non_k1_counts)}")
    add(f"  cycle_count_distribution={dict(sorted(Counter(non_k1_counts).items()))}")
    add(f"  extra_cycle_distribution={dict(sorted(Counter(extra_by_k[k] for k in ks if k != 1).items()))}")
    add("")
    add(f"max_cycles_k={max_cycles_k} max_cycles={counts[max_cycles_k]}")
    add(
        "max_period_cycle="
        f"k={max_period_cycle['k']},min={max_period_cycle['min_element']},"
        f"period={max_period_cycle['period']}"
    )
    add(
        "largest_cycle_element="
        f"k={max_element_cycle['k']},min={max_element_cycle['min_element']},"
        f"max={max_element_cycle['max_element']},period={max_element_cycle['period']}"
    )
    add(
        "largest_cycle_minimum="
        f"k={largest_minimum['k']},min={largest_minimum['min_element']},"
        f"period={largest_minimum['period']}"
    )
    add(f"all_cycle_minima_below_10000={all(c['min_element'] < 10000 for r in results for c in r['cycles'])}")
    add(f"cycles_with_max_element_ge_limit={len(outside_limit_cycles)}")
    for c in outside_limit_cycles:
        add(f"  outside_limit_cycle=k={c['k']},min={c['min_element']},period={c['period']},max={c['max_element']}")
    add(f"k_with_cycle_min_1={','.join(str(k) for k in min_1_ks)}")
    add(f"sum_states_visited={metadata['total_states_visited']}")
    add(f"sum_elapsed_seconds={metadata['total_elapsed_seconds']:.6f}")
    (OUT / "analysis.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))

    # Stacked SVG bar chart: one bar per k, base segment = trivial (k,2k)
    # cycle, upper segment = every other cycle found in the finite search.
    row_h = 22
    top = 92
    left = 92
    width = 1040
    chart_w = 760
    height = top + row_h * len(ks) + 78
    max_count = max(counts.values())
    scale = chart_w / max_count
    svg: list[str] = []
    svg.append(
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}">'
    )
    svg.append('<rect width="100%" height="100%" fill="#ffffff"/>')
    svg.append(
        '<text x="24" y="36" font-family="sans-serif" font-size="22" font-weight="700" '
        'fill="#1f2937">Cycles of shortcut maps T_k(n): n/2 if even, (3n+k)/2 if odd</text>'
    )
    svg.append(
        '<text x="24" y="60" font-family="sans-serif" font-size="14" fill="#4b5563">'
        'Starts 1 &lt;= n &lt; 1,000,000; odd k in 1..99 not divisible by 3. '
        'Gray = the always-present (k, 2k) cycle; blue = other cycles found.</text>'
    )
    # legend
    svg.append(f'<rect x="{width-250}" y="34" width="16" height="12" fill="#9ca3af"/>')
    svg.append(
        f'<text x="{width-228}" y="45" font-family="sans-serif" font-size="13" '
        'fill="#374151">trivial (k, 2k)</text>'
    )
    svg.append(f'<rect x="{width-250}" y="56" width="16" height="12" fill="#2563eb"/>')
    svg.append(
        f'<text x="{width-228}" y="67" font-family="sans-serif" font-size="13" '
        'fill="#374151">extra cycles</text>'
    )
    # light gridlines at integer counts
    for v in range(0, max_count + 1, 2):
        x = left + v * scale
        svg.append(
            f'<line x1="{x:.2f}" y1="{top-8}" x2="{x:.2f}" y2="{top + row_h*len(ks)}" '
            'stroke="#e5e7eb" stroke-width="1"/>'
        )
        svg.append(
            f'<text x="{x:.2f}" y="{top + row_h*len(ks) + 18}" text-anchor="middle" '
            f'font-family="sans-serif" font-size="11" fill="#6b7280">{v}</text>'
        )
    for i, k in enumerate(ks):
        y = top + i * row_h
        count = counts[k]
        extra = extra_by_k[k]
        trivial_w = scale
        extra_w = extra * scale
        svg.append(
            f'<text x="{left-12}" y="{y+14}" text-anchor="end" '
            f'font-family="sans-serif" font-size="13" fill="#111827">k={k}</text>'
        )
        svg.append(
            f'<rect x="{left}" y="{y+3}" width="{trivial_w:.2f}" height="14" fill="#9ca3af"/>'
        )
        if extra > 0:
            svg.append(
                f'<rect x="{left+trivial_w:.2f}" y="{y+3}" width="{extra_w:.2f}" '
                'height="14" fill="#2563eb"/>'
            )
        svg.append(
            f'<text x="{left + count*scale + 7:.2f}" y="{y+14}" '
            f'font-family="sans-serif" font-size="12" fill="#111827">{count}</text>'
        )
    svg.append(
        f'<text x="{left + chart_w/2:.2f}" y="{height-18}" text-anchor="middle" '
        'font-family="sans-serif" font-size="13" fill="#374151">number of cycles per k</text>'
    )
    svg.append("</svg>")
    (OUT / "cycle_counts.svg").write_text("\n".join(svg) + "\n")
    print(f"\nwrote {OUT / 'analysis.txt'}")
    print(f"wrote {OUT / 'cycle_counts.svg'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
