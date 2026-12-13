#!/usr/bin/env python3
"""Analyse the basin-resolved W06 filter census.

Reads out/w09-mirror-descent/basin_census.tsv and writes:

  census_analysis.txt       human-readable report
  basin_summary.tsv         survivor counts/rates/Wilson intervals per run
  basin_depth_counts.tsv    observed and exact expected first-depth counts
  homogeneity_tests.tsv     chi-square tests across basins/signs
  pairwise_rates.tsv        pairwise survivor-rate z tests

The null model is exact conditional on a uniform odd, 3-coprime start:
n mod 2^20 and n mod 3^14 are independent and uniform in their admissible
classes.  Basin membership is the only unmodelled variable.
"""
import ast
import math
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mirror_common as mc  # noqa: E402

S = 20
outdir = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")


def gammaincc(a, x):
    """Regularized upper incomplete gamma Q(a,x), Numerical Recipes style."""
    if x <= 0:
        return 1.0
    if x < a + 1.0:
        ap = a
        summ = 1.0 / a
        delta = summ
        for _ in range(10000):
            ap += 1.0
            delta *= x / ap
            summ += delta
            if abs(delta) < abs(summ) * 1e-14:
                break
        p = summ * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return max(0.0, min(1.0, 1.0 - p))
    b = x + 1.0 - a
    c = 1e300
    d = 1.0 / b
    h = d
    for i in range(1, 10000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < 1e-300:
            d = 1e-300
        c = b + an / c
        if abs(c) < 1e-300:
            c = 1e-300
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-14:
            break
    return math.exp(-x + a * math.log(x) - math.lgamma(a)) * h


def normal_two_sided(z):
    return math.erfc(abs(z) / math.sqrt(2.0))


def wilson(k, n, z=1.959963984540054):
    if n == 0:
        return (0.0, 0.0)
    p = k / n
    den = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n)) / den
    return center - half, center + half


def z_vs_rate(k, n, p):
    e = n * p
    return (k - e) / math.sqrt(e * (1.0 - p))


def z_diff(k1, n1, k2, n2):
    p1, p2 = k1 / n1, k2 / n2
    se = math.sqrt(p1 * (1 - p1) / n1 + p2 * (1 - p2) / n2)
    return (p1 - p2) / se if se else 0.0


def cat_key(k):
    return (k is None, -1 if k is None else k)


def homogeneity(name, rows_dicts):
    """Pearson chi-square test that several categorical samples share a law."""
    cats = sorted({k for row in rows_dicts for k in row}, key=cat_key)
    table = [[row.get(k, 0) for k in cats] for row in rows_dicts]
    row_totals = [sum(row) for row in table]
    col_totals = [sum(table[i][j] for i in range(len(table))) for j in range(len(cats))]
    total = sum(row_totals)
    chi2 = 0.0
    for i in range(len(table)):
        for j in range(len(cats)):
            e = row_totals[i] * col_totals[j] / total
            if e > 0:
                chi2 += (table[i][j] - e) ** 2 / e
    df = (len(table) - 1) * (len(cats) - 1)
    p = gammaincc(df / 2.0, chi2 / 2.0) if df > 0 else 1.0
    return {
        "test": name,
        "chi2": chi2,
        "df": df,
        "p": p,
        "n": total,
        "categories": len(cats),
        "row_totals": row_totals,
    }


def load_rows(path):
    rows = []
    with open(path) as f:
        header = f.readline().rstrip("\n").split("\t")
        for line in f:
            vals = line.rstrip("\n").split("\t")
            r = dict(zip(header, vals))
            for k in ("sign", "basin", "total", "fwd_survivors",
                      "rev_survivors", "both_survivors"):
                r[k] = int(r[k])
            for k in ("fwd_rate", "rev_rate", "both_rate",
                      "both_ci_low", "both_ci_high"):
                r[k] = float(r[k])
            r["fwd_first_depth"] = ast.literal_eval(r["fwd_first_depth"])
            rd = ast.literal_eval(r["rev_first_depth"])
            r["rev_first_depth"] = {(None if k == 255 else k): v
                                    for k, v in rd.items()}
            rows.append(r)
    return rows


def depth_label(d):
    return "alive" if d is None else str(d)


def main():
    path = os.path.join(outdir, "basin_census.tsv")
    rows = load_rows(path)

    # Exact admissible-class probabilities.
    fwd_first, fwd_alive = mc.forward_first_depth_by_word(S)
    _, dep, _, _ = mc.reverse_depth_map(S, -1)
    M = len(dep)
    fwd_odd_den = 2 ** (S - 1)
    rev_den = M - M // 3

    fwd_odd = {d: c for d, c in fwd_first.items() if d != 1}
    fwd_odd[None] = fwd_alive
    rev_elig = {d: dep.count(d) for d in range(1, S + 1) if dep.count(d)}
    rev_elig[None] = dep.count(255)
    p_fwd = {d: c / fwd_odd_den for d, c in fwd_odd.items()}
    p_rev = {d: c / rev_den for d, c in rev_elig.items()}
    p_both = p_fwd[None] * p_rev[None]

    lines = []
    lines.append(f"binary survival among odd = {p_fwd[None]:.15f}")
    lines.append(f"ternary survival among coprime3 = {p_rev[None]:.15f}")
    lines.append(f"binomial null combined survivor probability among eligible = {p_both:.15f}")
    lines.append("")

    # --- summary table -------------------------------------------------
    summary_rows = []
    summary_header = [
        "sign", "basin", "n",
        "fwd_survivors", "fwd_rate", "fwd_ci_low", "fwd_ci_high", "z_fwd",
        "rev_survivors", "rev_rate", "rev_ci_low", "rev_ci_high", "z_rev",
        "both_survivors", "both_rate", "both_ci_low", "both_ci_high", "z_both",
    ]
    for r in rows:
        n = r["total"]
        fci = wilson(r["fwd_survivors"], n)
        rci = wilson(r["rev_survivors"], n)
        bci = wilson(r["both_survivors"], n)
        summary_rows.append([
            f"{r['sign']:+d}", r["basin"], n,
            r["fwd_survivors"], f"{r['fwd_survivors']/n:.12f}",
            f"{fci[0]:.12f}", f"{fci[1]:.12f}",
            f"{z_vs_rate(r['fwd_survivors'], n, p_fwd[None]):+.6f}",
            r["rev_survivors"], f"{r['rev_survivors']/n:.12f}",
            f"{rci[0]:.12f}", f"{rci[1]:.12f}",
            f"{z_vs_rate(r['rev_survivors'], n, p_rev[None]):+.6f}",
            r["both_survivors"], f"{r['both_survivors']/n:.12f}",
            f"{bci[0]:.12f}", f"{bci[1]:.12f}",
            f"{z_vs_rate(r['both_survivors'], n, p_both):+.6f}",
        ])
    with open(os.path.join(outdir, "basin_summary.tsv"), "w") as f:
        f.write("\t".join(summary_header) + "\n")
        for row in summary_rows:
            f.write("\t".join(map(str, row)) + "\n")

    # --- per-depth observed vs exact expected --------------------------
    depth_rows = []
    for r in rows:
        n = r["total"]
        for d in sorted(p_fwd, key=cat_key):
            o = r["fwd_first_depth"].get(d, 0)
            e = n * p_fwd[d]
            z = (o - e) / math.sqrt(e * (1.0 - p_fwd[d]))
            depth_rows.append([
                f"{r['sign']:+d}", r["basin"], "binary", depth_label(d),
                o, f"{e:.6f}", f"{o/n:.12f}", f"{p_fwd[d]:.12f}", f"{z:+.6f}",
            ])
        for d in sorted(p_rev, key=cat_key):
            o = r["rev_first_depth"].get(d, 0)
            e = n * p_rev[d]
            z = (o - e) / math.sqrt(e * (1.0 - p_rev[d]))
            depth_rows.append([
                f"{r['sign']:+d}", r["basin"], "ternary", depth_label(d),
                o, f"{e:.6f}", f"{o/n:.12f}", f"{p_rev[d]:.12f}", f"{z:+.6f}",
            ])
    with open(os.path.join(outdir, "basin_depth_counts.tsv"), "w") as f:
        f.write("sign\tbasin\tfilter\tdepth\tobserved\texpected\trate_obs\trate_exact\tz\n")
        for row in depth_rows:
            f.write("\t".join(map(str, row)) + "\n")

    # --- chi-square homogeneity tests ----------------------------------
    def get(sign, basin):
        return next(r for r in rows if r["sign"] == sign and r["basin"] == basin)

    tests = []
    m123 = [get(-1, b) for b in (1, 5, 17)]
    tests.append(homogeneity("reverse_depth_3m_basins_1_5_17",
                             [r["rev_first_depth"] for r in m123]))
    tests.append(homogeneity("forward_depth_3m_basins_1_5_17",
                             [r["fwd_first_depth"] for r in m123]))
    tests.append(homogeneity("reverse_depth_all_four_runs",
                             [r["rev_first_depth"] for r in rows]))
    tests.append(homogeneity("forward_depth_all_four_runs",
                             [r["fwd_first_depth"] for r in rows]))
    tests.append(homogeneity("reverse_depth_3m_basin1_vs_3p_basin1",
                             [get(-1, 1)["rev_first_depth"], get(1, 1)["rev_first_depth"]]))
    tests.append(homogeneity("forward_depth_3m_basin1_vs_3p_basin1",
                             [get(-1, 1)["fwd_first_depth"], get(1, 1)["fwd_first_depth"]]))

    # Pairwise reverse/forward depth homogeneity among the 3n-1 basins.
    for i, b1 in enumerate((1, 5, 17)):
        for b2 in (1, 5, 17)[i + 1:]:
            tests.append(homogeneity(
                f"reverse_depth_3m_basin{b1}_vs_basin{b2}",
                [get(-1, b1)["rev_first_depth"], get(-1, b2)["rev_first_depth"]]))
            tests.append(homogeneity(
                f"forward_depth_3m_basin{b1}_vs_basin{b2}",
                [get(-1, b1)["fwd_first_depth"], get(-1, b2)["fwd_first_depth"]]))

    # Combined 2x2 filter-status independence within each run.
    for r in rows:
        n = r["total"]
        a = r["both_survivors"]
        b = r["fwd_survivors"] - a
        c = r["rev_survivors"] - a
        d = n - a - b - c
        row_totals = [a + b, c + d]
        col_totals = [a + c, b + d]
        chi2 = 0.0
        for i, row_counts in enumerate(((a, b), (c, d))):
            for j, o in enumerate(row_counts):
                e = row_totals[i] * col_totals[j] / n
                chi2 += (o - e) ** 2 / e
        tests.append({
            "test": f"filter_status_independence_sign{r['sign']:+d}_basin{r['basin']}",
            "chi2": chi2,
            "df": 1,
            "p": gammaincc(0.5, chi2 / 2.0),
            "n": n,
            "categories": 4,
            "row_totals": [n],
        })

    with open(os.path.join(outdir, "homogeneity_tests.tsv"), "w") as f:
        f.write("test\tchi2\tdf\tp\tn\tcategories\n")
        for t in tests:
            f.write(f"{t['test']}\t{t['chi2']:.9f}\t{t['df']}\t{t['p']:.9f}\t"
                    f"{t['n']}\t{t['categories']}\n")

    lines.append("PER-RUN SUMMARY (exact null rate; Wilson 95% intervals)")
    lines.append("\t".join(summary_header))
    for row in summary_rows:
        lines.append("\t".join(map(str, row)))
    lines.append("")

    lines.append("CHI-SQUARE HOMOGENEITY TESTS")
    lines.append("test\tchi2\tdf\tp\tn\tcategories\trow_totals")
    for t in tests:
        lines.append(f"{t['test']}\t{t['chi2']:.6f}\t{t['df']}\t{t['p']:.9f}\t"
                     f"{t['n']}\t{t['categories']}\t{t['row_totals']}")
    lines.append("")

    # --- pairwise survivor-rate comparisons ----------------------------
    pairwise = []
    pairwise.append(("fwd_3m_basin1_vs_basin5", "fwd_survivors",
                     get(-1, 1), get(-1, 5)))
    pairwise.append(("fwd_3m_basin1_vs_basin17", "fwd_survivors",
                     get(-1, 1), get(-1, 17)))
    pairwise.append(("fwd_3m_basin5_vs_basin17", "fwd_survivors",
                     get(-1, 5), get(-1, 17)))
    pairwise.append(("rev_3m_basin1_vs_basin5", "rev_survivors",
                     get(-1, 1), get(-1, 5)))
    pairwise.append(("rev_3m_basin1_vs_basin17", "rev_survivors",
                     get(-1, 1), get(-1, 17)))
    pairwise.append(("rev_3m_basin5_vs_basin17", "rev_survivors",
                     get(-1, 5), get(-1, 17)))
    pairwise.append(("both_3m_basin1_vs_basin5", "both_survivors",
                     get(-1, 1), get(-1, 5)))
    pairwise.append(("both_3m_basin1_vs_basin17", "both_survivors",
                     get(-1, 1), get(-1, 17)))
    pairwise.append(("both_3m_basin5_vs_basin17", "both_survivors",
                     get(-1, 5), get(-1, 17)))
    for b in (1, 5, 17):
        pairwise.append((f"both_3m_basin{b}_vs_3p_basin1", "both_survivors",
                         get(-1, b), get(1, 1)))
    with open(os.path.join(outdir, "pairwise_rates.tsv"), "w") as f:
        f.write("comparison\tendpoint\trate_a\trate_b\tdifference\tz\tp_two_sided\n")
        for name, field, a, b in pairwise:
            pa = a[field] / a["total"]
            pb = b[field] / b["total"]
            z = z_diff(a[field], a["total"], b[field], b["total"])
            f.write(f"{name}\t{field}\t{pa:.12f}\t{pb:.12f}\t{pa-pb:+.12f}\t"
                    f"{z:+.6f}\t{normal_two_sided(z):.9f}\n")
    lines.append("PAIRWISE SURVIVOR-RATE COMPARISONS")
    lines.append("comparison\tendpoint\trate_a\trate_b\tdifference\tz\tp_two_sided")
    for name, field, a, b in pairwise:
        pa = a[field] / a["total"]
        pb = b[field] / b["total"]
        z = z_diff(a[field], a["total"], b[field], b["total"])
        lines.append(f"{name}\t{field}\t{pa:.12f}\t{pb:.12f}\t{pa-pb:+.12f}\t"
                     f"{z:+.6f}\t{normal_two_sided(z):.9f}")
    lines.append("")

    lines.append("PER-DEPTH OBSERVED/EXPECTED (files: basin_depth_counts.tsv)")
    lines.append("sign\tbasin\tfilter\tdepth\tobserved\texpected\trate_obs\trate_exact\tz")
    for row in depth_rows:
        lines.append("\t".join(map(str, row)))

    out = "\n".join(lines) + "\n"
    with open(os.path.join(outdir, "census_analysis.txt"), "w") as f:
        f.write(out)
    print(out)


if __name__ == "__main__":
    main()
