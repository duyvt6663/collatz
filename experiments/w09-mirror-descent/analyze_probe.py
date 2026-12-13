#!/usr/bin/env python3
"""Compare basin composition inside sampled filter classes with the global census.

Reads:
  out/w09-mirror-descent/class_basin_probe.tsv
  out/w09-mirror-descent/basin_census.tsv

Writes:
  out/w09-mirror-descent/probe_basin_composition.tsv

The probe draws large eligible representatives (odd, not divisible by 3) from
depth-20 survivor classes and records which 3n-1 basin they reach.  If a filter
class identifies a basin, the sampled basin composition should differ strongly
from the global basin proportions.  The test below is descriptive: the 12 reps
within a class are not independent, so the nominal chi-square p-values are not
a formal sampling guarantee.
"""
import ast
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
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
        return max(0.0, min(1.0, 1.0 - summ * math.exp(-x + a * math.log(x) - math.lgamma(a))))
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


def read_tsv(path):
    with open(path) as f:
        header = f.readline().rstrip("\n").split("\t")
        for line in f:
            yield dict(zip(header, line.rstrip("\n").split("\t")))


# Global 3n-1 basin totals from the 1,000,000-eligible-start census.
census = [r for r in read_tsv(os.path.join(outdir, "basin_census.tsv"))
          if int(r["sign"]) == -1]
global_counts = {int(r["basin"]): int(r["total"]) for r in census}
assert sum(global_counts.values()) == 1_000_000, global_counts
N = sum(global_counts.values())

probe_rows = list(read_tsv(os.path.join(outdir, "class_basin_probe.tsv")))
probes = {
    r["kind"]: {int(b): int(c) for b, c in ast.literal_eval(r["rep_basin_counts"]).items()}
    for r in probe_rows
}

out_rows = []
for kind, counts in probes.items():
    n = sum(counts.values())
    expected = {b: n * global_counts[b] / N for b in global_counts}
    chi2 = sum((counts[b] - expected[b]) ** 2 / expected[b] for b in global_counts)
    p = gammaincc(1.0, chi2 / 2.0)  # df = 2
    out_rows.append({
        "kind": kind,
        "eligible_reps": n,
        "basin1": counts[1],
        "basin5": counts[5],
        "basin17": counts[17],
        "expected_basin1": expected[1],
        "expected_basin5": expected[5],
        "expected_basin17": expected[17],
        "chi2_vs_global": chi2,
        "df": 2,
        "p_vs_global": p,
    })

# Homogeneity across the three probe families (3 x 3 table).
cats = (1, 5, 17)
rows = [probes[k] for k in probes]
row_totals = [sum(r.values()) for r in rows]
col_totals = [sum(r[b] for r in rows) for b in cats]
total = sum(row_totals)
chi2_h = 0.0
for i, r in enumerate(rows):
    for j, b in enumerate(cats):
        e = row_totals[i] * col_totals[j] / total
        chi2_h += (r[b] - e) ** 2 / e
df_h = (len(rows) - 1) * (len(cats) - 1)
p_h = gammaincc(df_h / 2.0, chi2_h / 2.0)

path = os.path.join(outdir, "probe_basin_composition.tsv")
with open(path, "w") as f:
    f.write("kind\teligible_reps\tbasin1\tbasin5\tbasin17\t"
            "expected_basin1\texpected_basin5\texpected_basin17\t"
            "chi2_vs_global\tdf\tp_vs_global\n")
    for r in out_rows:
        f.write(f"{r['kind']}\t{r['eligible_reps']}\t{r['basin1']}\t{r['basin5']}\t{r['basin17']}\t"
                f"{r['expected_basin1']:.6f}\t{r['expected_basin5']:.6f}\t{r['expected_basin17']:.6f}\t"
                f"{r['chi2_vs_global']:.9f}\t{r['df']}\t{r['p_vs_global']:.9f}\n")
    f.write(f"all_three_homogeneity\t{total}\t"
            f"{col_totals[0]}\t{col_totals[1]}\t{col_totals[2]}\t\t\t\t"
            f"{chi2_h:.9f}\t{df_h}\t{p_h:.9f}\n")

print(open(path).read())
print(f"global 3n-1 basin counts from basin_census.tsv: {global_counts}")
print("wrote", path)
