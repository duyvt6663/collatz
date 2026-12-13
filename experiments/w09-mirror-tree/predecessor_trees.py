#!/usr/bin/env python3
"""Exact predecessor-tree growth for shortcut maps (3x+c)/2 / x/2.

Map:
    T_c(x) = x/2          if x is even
    T_c(x) = (3x+c)/2     if x is odd

We study c = +1 (3n+1), c = -1 (3n-1), and c = +5 (3x+5).
For each specified cycle, the roots at depth 0 are *all* cycle members.
At each reverse step every node x has the even predecessor 2x and, when
(2x-c)/3 is a positive integer, the odd predecessor (2x-c)/3.  An odd
predecessor is automatically odd for the odd c values used here.  We do not
re-enter any cycle member, so a node at depth d is exactly a positive
non-cycle integer whose forward orbit first meets that cycle after d steps.

Everything that is a count or an integer node is kept in Python integers.
Floats occur only in log-linear fits and p-value diagnostics.
"""
from __future__ import annotations

import argparse
import csv
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

# c, basin minimum, cycle in forward order.  The cycles (and the extra c=5
# basin at 5, which the brief's "among others" permits) were encountered by
# discover_cycles.py from starts <= 2,000,000.
BASINS = [
    (1, 1, (1, 2)),
    (-1, 1, (1,)),
    (-1, 5, (5, 7, 10)),
    (-1, 17, (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34)),
    (5, 1, (1, 4, 2)),
    (5, 5, (5, 10)),
    (5, 19, (19, 31, 49, 76, 38)),
    (5, 23, (23, 37, 58, 29, 46)),
    (5, 187, (187, 283, 427, 643, 967, 1453, 2182, 1091, 1639, 2461, 3694,
              1847, 2773, 4162, 2081, 3124, 1562, 781, 1174, 587, 883, 1327,
              1993, 2992, 1496, 748, 374)),
    (5, 347, (347, 523, 787, 1183, 1777, 2668, 1334, 667, 1003, 1507,
              2263, 3397, 5098, 2549, 3826, 1913, 2872, 1436, 718, 359,
              541, 814, 407, 613, 922, 461, 694)),
]

SELECTED_DEPTHS = [1, 2, 3, 5, 10, 20, 30, 40]
DETAIL_DEPTHS = [10, 20, 30, 40]


def T(x: int, c: int) -> int:
    """One shortcut step, exact Python integer arithmetic."""
    return (3 * x + c) // 2 if (x & 1) else x // 2


def label(c: int, basin_min: int) -> str:
    if c == 1:
        return "3n+1:min1"
    if c == -1:
        return f"3n-1:min{basin_min}"
    return f"3x+5:min{basin_min}"


def verify_cycle(c: int, cycle: tuple[int, ...]) -> None:
    assert cycle, "cycle must be non-empty"
    assert len(set(cycle)) == len(cycle), cycle
    assert min(cycle) > 0
    for i, x in enumerate(cycle):
        assert T(x, c) == cycle[(i + 1) % len(cycle)], (c, cycle)


def preimages(x: int, c: int) -> list[int]:
    """Positive predecessors of x under T_c, in [2x, (2x-c)/3] order."""
    ys = [2 * x]
    q = 2 * x - c
    if q > 0 and q % 3 == 0:
        y = q // 3
        assert y > 0 and (y & 1), (x, c, y)
        ys.append(y)
    return ys


def residue_counts(level: list[int], modulus: int) -> list[int]:
    cnt = Counter(x % modulus for x in level)
    return [cnt[i] for i in range(modulus)]


def branch_residue(c: int) -> int:
    """The mod-3 residue of x for which the odd predecessor exists."""
    if c == 1:
        return 2
    if c == -1:
        return 1
    if c == 5:
        return 1
    raise ValueError(c)


def build_tree(c: int, cycle: tuple[int, ...], max_depth: int):
    """Return per-depth exact count metrics for one cycle basin.

    Row d contains:
      node_count, mod3 counts, mod9 counts,
      raw degree counts at level d (all positive predecessors),
      effective degree counts for new reverse children at level d
    For d >= 1 the effective degrees equal the raw degrees because a cycle
    member cannot be a predecessor of a non-cycle node.  At d=0 a root can
    have its cycle predecessor suppressed, so effective degrees are measured
    directly while depth 1 is generated.
    """
    verify_cycle(c, cycle)
    level = list(cycle)
    visited = set(level)
    rows = []

    def base_row(depth: int, nodes: list[int]) -> dict:
        n = len(nodes)
        r3 = residue_counts(nodes, 3)
        r9 = residue_counts(nodes, 9)
        r = branch_residue(c)
        raw_degree1 = n - r3[r]
        raw_degree2 = r3[r]
        row = {
            "depth": depth,
            "node_count": n,
            "mod3_0": r3[0], "mod3_1": r3[1], "mod3_2": r3[2],
            "raw_degree1_at_depth": raw_degree1,
            "raw_degree2_at_depth": raw_degree2,
        }
        for i, v in enumerate(r9):
            row[f"mod9_{i}"] = v
        return row

    row0 = base_row(0, level)
    rows.append(row0)

    for d in range(1, max_depth + 1):
        next_level: list[int] = []
        effective_deg = [0, 0, 0]
        for x in level:
            ys = preimages(x, c)
            new_children = 0
            for y in ys:
                if y not in visited:
                    visited.add(y)
                    next_level.append(y)
                    new_children += 1
            assert 0 <= new_children <= 2, (c, x, ys, new_children)
            effective_deg[new_children] += 1

        # For non-root levels all raw predecessors must be new.  The only
        # possible suppressed predecessor is a cycle edge at depth 0.
        if d >= 2:
            assert effective_deg[0] == 0, (c, d, effective_deg)

        level = next_level
        row = base_row(d, level)
        # For non-root levels every positive predecessor is new (otherwise a
        # cycle member would have a non-cycle forward predecessor), so the
        # effective new-child degree distribution equals the raw one.
        row["effective_degree0_at_depth"] = 0
        row["effective_degree1_at_depth"] = row["raw_degree1_at_depth"]
        row["effective_degree2_at_depth"] = row["raw_degree2_at_depth"]
        rows.append(row)

        if d >= 2:
            assert effective_deg[0] == 0, (c, d, effective_deg)

    # Row 0 needs direct effective-degree measurement from generation of d=1.
    # It was saved in the d=1 loop only transiently, so reconstruct it from
    # the raw root degrees minus suppressed cycle edges.  Rather than infer,
    # recompute explicitly over roots.
    eff0 = [0, 0, 0]
    for x in cycle:
        n_new = sum(1 for y in preimages(x, c) if y not in set(cycle))
        eff0[n_new] += 1
    rows[0]["effective_degree0_at_depth"] = eff0[0]
    rows[0]["effective_degree1_at_depth"] = eff0[1]
    rows[0]["effective_degree2_at_depth"] = eff0[2]

    assert rows[max_depth]["node_count"] == len(level)
    return rows


def log_fit(counts: list[int], lo: int, hi: int):
    """Least-squares fit log(N_d) = a + b d over d=lo..hi."""
    xs = list(range(lo, hi + 1))
    ys = [math.log(counts[d]) for d in xs]
    xm = sum(xs) / len(xs)
    ym = sum(ys) / len(ys)
    sxx = sum((x - xm) ** 2 for x in xs)
    sxy = sum((x - xm) * (y - ym) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = ym - slope * xm
    ss_res = sum((y - (intercept + slope * x)) ** 2 for x, y in zip(xs, ys))
    ss_tot = sum((y - ym) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot if ss_tot else 1.0
    return slope, math.exp(slope), r2


def log_ratio_fit(counts_a: list[int], counts_b: list[int], lo: int, hi: int):
    """Slope of log(N_a(d)/N_b(d)) over a depth window."""
    xs = list(range(lo, hi + 1))
    ys = [math.log(counts_a[d]) - math.log(counts_b[d]) for d in xs]
    xm = sum(xs) / len(xs)
    ym = sum(ys) / len(ys)
    sxx = sum((x - xm) ** 2 for x in xs)
    sxy = sum((x - xm) * (y - ym) for x, y in zip(xs, ys))
    return sxy / sxx


def chi2_sf_even(x: float, df: int) -> float:
    """Survival function of chi-square with an even number of degrees."""
    assert df > 0 and df % 2 == 0
    h = x / 2.0
    return math.exp(-h) * sum(h ** j / math.factorial(j) for j in range(df // 2))


def pearson_uniform(counts: list[int]) -> tuple[float, float]:
    n = sum(counts)
    k = len(counts)
    e = n / k
    stat = sum((v - e) ** 2 / e for v in counts)
    return stat, chi2_sf_even(stat, k - 1)


def pearson_two_samples(a: list[int], b: list[int]) -> tuple[float, float]:
    """Naive two-sample multinomial chi-square scale check."""
    na, nb, nt = sum(a), sum(b), sum(a) + sum(b)
    stat = 0.0
    for x, y in zip(a, b):
        ea = (x + y) * na / nt
        eb = (x + y) * nb / nt
        if ea:
            stat += (x - ea) ** 2 / ea
        if eb:
            stat += (y - eb) ** 2 / eb
    return stat, chi2_sf_even(stat, len(a) - 1)


def total_variation(a: list[int], b: list[int]) -> Fraction:
    sa, sb = sum(a), sum(b)
    return Fraction(1, 2) * sum(
        abs(Fraction(x, sa) - Fraction(y, sb)) for x, y in zip(a, b)
    )


def write_csv(path: Path, rows: list[dict], fieldnames: list[str]) -> None:
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        for row in rows:
            w.writerow(row)


def fmt_frac(fr: Fraction) -> str:
    return f"{fr.numerator}/{fr.denominator}"


def md_table(headers: list[str], rows: list[list[object]]) -> str:
    out = ["| " + " | ".join(headers) + " |",
           "|" + "|".join(["---"] * len(headers)) + "|"]
    for row in rows:
        out.append("| " + " | ".join(str(x) for x in row) + " |")
    return "\n".join(out)


def make_svg(path: Path, all_rows: dict[str, list[dict]], max_depth: int) -> None:
    """Simple dependency-free log-count SVG line plot."""
    W, H = 1080, 620
    left, right, top, bottom = 75, 300, 45, 65
    pw, ph = W - left - right, H - top - bottom
    xs = list(range(1, max_depth + 1))
    vals = []
    for rows in all_rows.values():
        vals.extend(math.log10(rows[d]["node_count"]) for d in xs if rows[d]["node_count"] > 0)
    ymin, ymax = -0.05, max(vals) + 0.15
    def sx(d): return left + (d - 1) * pw / (max_depth - 1)
    def sy(v): return top + (ymax - v) * ph / (ymax - ymin)

    colors = {
        (1, 1): "#c0392b",
        (-1, 1): "#1f4e79", (-1, 5): "#2e75b6", (-1, 17): "#5b9bd5",
        (5, 1): "#548235", (5, 5): "#70ad47", (5, 19): "#a9d18e",
        (5, 23): "#7f6000", (5, 187): "#bf9000", (5, 347): "#ffc000",
    }
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
             '<rect width="100%" height="100%" fill="white"/>',
             f'<text x="{left}" y="25" font-family="sans-serif" font-size="19" font-weight="bold">Predecessor-tree level counts, log10 scale</text>']
    # grid and axes
    for tick in range(0, 7):
        yy = sy(tick)
        if top <= yy <= top + ph:
            parts.append(f'<line x1="{left}" y1="{yy:.2f}" x2="{left+pw}" y2="{yy:.2f}" stroke="#dddddd"/>')
            parts.append(f'<text x="{left-12}" y="{yy+5:.2f}" text-anchor="end" font-family="sans-serif" font-size="12">{tick}</text>')
    for d in [1, 5, 10, 15, 20, 25, 30, 35, 40]:
        parts.append(f'<line x1="{sx(d):.2f}" y1="{top}" x2="{sx(d):.2f}" y2="{top+ph}" stroke="#eeeeee"/>')
        parts.append(f'<text x="{sx(d):.2f}" y="{top+ph+22}" text-anchor="middle" font-family="sans-serif" font-size="12">{d}</text>')
    parts.append(f'<line x1="{left}" y1="{top}" x2="{left}" y2="{top+ph}" stroke="black"/>')
    parts.append(f'<line x1="{left}" y1="{top+ph}" x2="{left+pw}" y2="{top+ph}" stroke="black"/>')
    parts.append(f'<text x="{left+pw/2}" y="{H-15}" text-anchor="middle" font-family="sans-serif" font-size="14">depth d (cycle set at d=0)</text>')
    parts.append(f'<text x="18" y="{top+ph/2}" text-anchor="middle" transform="rotate(-90 18 {top+ph/2})" font-family="sans-serif" font-size="14">log10 N_d</text>')
    for key, rows in all_rows.items():
        pts = " ".join(f"{sx(d):.2f},{sy(math.log10(rows[d]['node_count'])):.2f}" for d in xs)
        parts.append(f'<polyline points="{pts}" fill="none" stroke="{colors[key]}" stroke-width="2.4"/>')
    # legend
    y = top + 15
    for key, rows in all_rows.items():
        color = colors[key]
        lab = label(*key)
        parts.append(f'<line x1="{left+pw+25}" y1="{y}" x2="{left+pw+55}" y2="{y}" stroke="{color}" stroke-width="3"/>')
        parts.append(f'<text x="{left+pw+62}" y="{y+4}" font-family="sans-serif" font-size="12">{lab}</text>')
        y += 21
    parts.append("</svg>")
    path.write_text("\n".join(parts) + "\n")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-depth", type=int, default=40)
    ap.add_argument("--out-dir", type=Path, default=Path("out"))
    args = ap.parse_args()
    out = args.out_dir
    out.mkdir(parents=True, exist_ok=True)

    all_rows: dict[tuple[int, int], list[dict]] = {}
    for c, basin_min, cycle in BASINS:
        key = (c, basin_min)
        rows = build_tree(c, cycle, args.max_depth)
        all_rows[key] = rows
        print(f"built {label(c, basin_min)}: period {len(cycle)}, "
              f"N_{args.max_depth} = {rows[args.max_depth]['node_count']}, "
              f"total visited = {sum(r['node_count'] for r in rows)}")

    # counts_by_depth.csv
    count_fields = ["map", "c", "basin_min", "cycle_period", "depth", "node_count",
                    "mod3_0", "mod3_1", "mod3_2"] + [f"mod9_{i}" for i in range(9)] + [
                    "raw_degree1_at_depth", "raw_degree2_at_depth",
                    "effective_degree0_at_depth", "effective_degree1_at_depth",
                    "effective_degree2_at_depth"]
    count_rows = []
    for (c, bmin), rows in all_rows.items():
        for r in rows:
            count_rows.append({"map": label(c, bmin), "c": c, "basin_min": bmin,
                               "cycle_period": next(len(cy) for cc, bb, cy in BASINS
                                                    if cc == c and bb == bmin),
                               **r})
    write_csv(out / "counts_by_depth.csv", count_rows, count_fields)

    # growth_fits.csv
    plus1 = all_rows[(1, 1)]
    plus1_counts = [r["node_count"] for r in plus1]
    growth_rows = []
    for (c, bmin), rows in all_rows.items():
        ns = [r["node_count"] for r in rows]
        row = {
            "map": label(c, bmin), "c": c, "basin_min": bmin,
            "cycle_period": next(len(cy) for cc, bb, cy in BASINS if cc == c and bb == bmin),
            "N_40": ns[args.max_depth],
            "neighbor_ratio_d40": ns[40] / ns[39],
            "ratio_to_3n1_at_20": ns[20] / plus1_counts[20],
            "ratio_to_3n1_at_30": ns[30] / plus1_counts[30],
            "ratio_to_3n1_at_40": ns[40] / plus1_counts[40],
            "ratio_slope_to_3n1_20_40": log_ratio_fit(ns, plus1_counts, 20, 40),
            "ratio_slope_to_3n1_30_40": log_ratio_fit(ns, plus1_counts, 30, 40),
        }
        for lo in (10, 20, 30):
            slope, lam, r2 = log_fit(ns, lo, 40)
            row[f"fit_{lo}_40_slope"] = slope
            row[f"fit_{lo}_40_lambda"] = lam
            row[f"fit_{lo}_40_r2"] = r2
        growth_rows.append(row)
    growth_fields = list(growth_rows[0].keys())
    write_csv(out / "growth_fits.csv", growth_rows, growth_fields)

    # pairwise comparisons against the 3n+1 single positive basin
    pair_rows = []
    for (c, bmin), rows in all_rows.items():
        if (c, bmin) == (1, 1):
            continue
        for d in range(1, args.max_depth + 1):
            a, b = rows[d], plus1[d]
            a3 = [a["mod3_0"], a["mod3_1"], a["mod3_2"]]
            b3 = [b["mod3_0"], b["mod3_1"], b["mod3_2"]]
            a9 = [a[f"mod9_{i}"] for i in range(9)]
            b9 = [b[f"mod9_{i}"] for i in range(9)]
            tv3, tv9 = total_variation(a3, b3), total_variation(a9, b9)
            ch3, p3 = pearson_two_samples(a3, b3)
            ch9, p9 = pearson_two_samples(a9, b9)
            pair_rows.append({
                "map": label(c, bmin), "c": c, "basin_min": bmin, "depth": d,
                "N_map": a["node_count"], "N_3n1": b["node_count"],
                "tv_mod3_num": tv3.numerator, "tv_mod3_den": tv3.denominator,
                "tv_mod3": float(tv3),
                "tv_mod9_num": tv9.numerator, "tv_mod9_den": tv9.denominator,
                "tv_mod9": float(tv9),
                "chi2_equal_mod3": ch3, "p_equal_mod3": p3,
                "chi2_equal_mod9": ch9, "p_equal_mod9": p9,
                "degree2_frac_map": (a["raw_degree2_at_depth"] / a["node_count"] if a["node_count"] else None),
                "degree2_frac_3n1": (b["raw_degree2_at_depth"] / b["node_count"] if b["node_count"] else None),
            })
    write_csv(out / "pairwise_vs_3n1.csv", pair_rows, list(pair_rows[0].keys()))

    # uniform-residue diagnostics at every depth
    noise_rows = []
    for (c, bmin), rows in all_rows.items():
        for r in rows:
            a3 = [r["mod3_0"], r["mod3_1"], r["mod3_2"]]
            a9 = [r[f"mod9_{i}"] for i in range(9)]
            ch3, p3 = pearson_uniform(a3)
            ch9, p9 = pearson_uniform(a9)
            tv3 = total_variation(a3, [1, 1, 1])
            tv9 = total_variation(a9, [1] * 9)
            noise_rows.append({
                "map": label(c, bmin), "c": c, "basin_min": bmin,
                "depth": r["depth"], "node_count": r["node_count"],
                "chi2_uniform_mod3": ch3, "p_uniform_mod3": p3,
                "tv_from_uniform_mod3": float(tv3),
                "chi2_uniform_mod9": ch9, "p_uniform_mod9": p9,
                "tv_from_uniform_mod9": float(tv9),
            })
    write_csv(out / "uniform_residue_diagnostics.csv", noise_rows, list(noise_rows[0].keys()))

    # Human-readable tables.
    by_label = {label(c, bm): rows for (c, bm), rows in all_rows.items()}
    labels = list(by_label.keys())

    t1 = []
    for lab in labels:
        rows = by_label[lab]
        period = next(len(cy) for cc, bb, cy in BASINS if label(cc, bb) == lab)
        t1.append([lab, period] + [rows[d]["node_count"] for d in SELECTED_DEPTHS])
    table_counts = md_table(["basin", "period"] + [f"N_{d}" for d in SELECTED_DEPTHS], t1)

    t2 = []
    for lab in labels:
        rows = by_label[lab]
        for d in DETAIL_DEPTHS:
            r = rows[d]
            t2.append([lab, d, r["node_count"], r["mod3_0"], r["mod3_1"], r["mod3_2"]])
    table_mod3 = md_table(["basin", "depth", "N", "mod3=0", "mod3=1", "mod3=2"], t2)

    t3 = []
    for lab in labels:
        rows = by_label[lab]
        for d in DETAIL_DEPTHS:
            r = rows[d]
            t3.append([lab, d, r["node_count"]] + [r[f"mod9_{i}"] for i in range(9)])
    table_mod9 = md_table(["basin", "depth", "N"] + [f"r{i}" for i in range(9)], t3)

    t4 = []
    for row in growth_rows:
        t4.append([row["map"], row["cycle_period"], row["N_40"],
                   f"{row['neighbor_ratio_d40']:.9f}",
                   f"{row['fit_20_40_lambda']:.9f}",
                   f"{row['fit_30_40_lambda']:.9f}",
                   f"{row['ratio_to_3n1_at_40']:.6f}",
                   f"{row['ratio_slope_to_3n1_20_40']:.3e}"])
    table_growth = md_table(["basin", "period", "N_40", "N40/N39",
                             "lambda fit 20-40", "lambda fit 30-40",
                             "N40 ratio to 3n+1", "log-ratio slope 20-40"], t4)

    t5 = []
    for row in pair_rows:
        if row["depth"] in DETAIL_DEPTHS:
            t5.append([row["map"], row["depth"], row["N_map"], row["N_3n1"],
                       f"{row['tv_mod3']:.6f}", f"{row['tv_mod9']:.6f}",
                       f"{row['p_equal_mod3']:.3g}", f"{row['p_equal_mod9']:.3g}"])
    table_pair = md_table(["basin", "depth", "N basin", "N 3n+1",
                           "TV mod3", "TV mod9", "naive p mod3", "naive p mod9"], t5)

    t6 = []
    for lab in labels:
        rows = by_label[lab]
        t6.append([lab] + [
            (f"{rows[d]['raw_degree2_at_depth']}/{rows[d]['node_count']} = "
             f"{rows[d]['raw_degree2_at_depth']/rows[d]['node_count']:.6f}")
            for d in DETAIL_DEPTHS
        ])
    table_branch = md_table(["basin"] + [f"degree-2 frac at d={d}" for d in DETAIL_DEPTHS], t6)

    t7 = []
    for lab in labels:
        rows = by_label[lab]
        rr = [x for x in noise_rows if x["map"] == lab]
        for d in DETAIL_DEPTHS:
            r = next(x for x in rr if x["depth"] == d)
            t7.append([lab, d, r["node_count"],
                       f"{r['tv_from_uniform_mod3']:.6f}", f"{r['p_uniform_mod3']:.3g}",
                       f"{r['tv_from_uniform_mod9']:.6f}", f"{r['p_uniform_mod9']:.3g}"])
    table_uniform = md_table(["basin", "depth", "N", "TV from uniform mod3",
                              "p mod3", "TV from uniform mod9", "p mod9"], t7)

    md = f"""# W09 mirror-tree tables

Generated by `python3 predecessor_trees.py --max-depth {args.max_depth} --out-dir out`
from the exact Python-integer computation.  Depth 0 is the whole cycle set;
depth d>=1 contains the non-cycle positive nodes whose forward orbit first
meets that cycle after d shortcut steps.  `N_d` is the exact node count.

## 1. Level counts

{table_counts}

## 2. Residue counts mod 3

{table_mod3}

## 3. Residue counts mod 9

{table_mod9}

## 4. Growth fits and comparison with the single 3n+1 basin

`lambda` is exp(slope) in a least-squares fit of log(N_d) against d.
The last column is the fitted slope of log(N_basin(d)/N_3n+1(d)); zero means
equal exponential growth over depths 20-40.

{table_growth}

## 5. Pairwise distributions against the 3n+1 basin

TV is total variation of normalized residue profiles.  The p-values are a
*naive multinomial scale check only*; tree nodes are deterministic and not
independent draws.

{table_pair}

## 6. Branching: fraction of depth-d nodes having two inverse children

For every non-root level this fraction is exactly the fraction of nodes in
the mod-3 class that permits an odd predecessor (class 2 for 3n+1, class 1
for 3n-1 and 3x+5).  For d>0 it is also `N_(d+1)/N_d - 1`.

{table_branch}

## 7. Residue profiles against the common uniform limit

The expected common profile is uniform in each modulus.  TV is the total
variation distance from that uniform profile.  Again the p-values are a
scale check, not a test of independent random nodes.

{table_uniform}
"""
    (out / "TABLES.md").write_text(md)
    make_svg(out / "growth_counts.svg", all_rows, args.max_depth)

    print(f"wrote {out/'counts_by_depth.csv'}")
    print(f"wrote {out/'growth_fits.csv'}")
    print(f"wrote {out/'pairwise_vs_3n1.csv'}")
    print(f"wrote {out/'uniform_residue_diagnostics.csv'}")
    print(f"wrote {out/'TABLES.md'}")
    print(f"wrote {out/'growth_counts.svg'}")


if __name__ == "__main__":
    main()
