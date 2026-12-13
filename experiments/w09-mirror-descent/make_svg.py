#!/usr/bin/env python3
"""Draw a small descriptive SVG of survivor rates from basin_summary.tsv.

No statistical model is added here; the error bars are the Wilson 95%
intervals already written by analyze_census.py.
"""
import csv
import os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "out", "w09-mirror-descent")


def esc(s):
    return str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


rows = []
with open(os.path.join(OUT, "basin_summary.tsv")) as f:
    for r in csv.DictReader(f, delimiter="\t"):
        rows.append(r)

labels = [f"3n-1 b{r['basin']}" if r["sign"] == "-1" else "3n+1 b1" for r in rows]
series = [
    ("fwd", "binary filter", "#1f77b4"),
    ("rev", "ternary filter", "#d62728"),
    ("both", "combined filter", "#2ca02c"),
]
W, H = 960, 430
left, right, top, bottom = 65, 25, 45, 95
panel_w = (W - left - right) / 3
plot_h = H - top - bottom

parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}">',
         '<rect width="100%" height="100%" fill="white"/>',
         f'<text x="{W/2}" y="24" text-anchor="middle" font-family="sans-serif" '
         'font-size="16">W06 filter survivor rates by basin (descriptive; 95% Wilson bars)</text>']
for pi, (key, title, color) in enumerate(series):
    vals = [float(r[f"{key}_rate"]) for r in rows]
    los = [float(r[f"{key}_ci_low"]) for r in rows]
    his = [float(r[f"{key}_ci_high"]) for r in rows]
    ymin = min(los + vals)
    ymax = max(his + vals)
    pad = max(1e-6, (ymax - ymin) * 0.15)
    ymin = max(0.0, ymin - pad)
    ymax = ymax + pad
    x0 = left + pi * panel_w
    y_of = lambda v: top + plot_h - (v - ymin) / (ymax - ymin) * plot_h
    parts.append(f'<text x="{x0+panel_w/2:.1f}" y="{top-12}" text-anchor="middle" '
                 f'font-family="sans-serif" font-size="13">{esc(title)}</text>')
    parts.append(f'<line x1="{x0:.1f}" y1="{top}" x2="{x0:.1f}" y2="{top+plot_h}" stroke="#444"/>')
    parts.append(f'<line x1="{x0:.1f}" y1="{top+plot_h}" x2="{x0+panel_w-12:.1f}" '
                 f'y2="{top+plot_h}" stroke="#444"/>')
    # y ticks: 3 values
    for frac in (0.0, 0.5, 1.0):
        v = ymin + frac * (ymax - ymin)
        y = y_of(v)
        parts.append(f'<line x1="{x0-4:.1f}" y1="{y:.1f}" x2="{x0:.1f}" y2="{y:.1f}" stroke="#444"/>')
        parts.append(f'<text x="{x0-7:.1f}" y="{y+4:.1f}" text-anchor="end" '
                     f'font-family="sans-serif" font-size="10">{v:.4f}</text>')
    n = len(rows)
    slot = (panel_w - 25) / n
    barw = slot * 0.55
    for i, (lab, val, lo, hi) in enumerate(zip(labels, vals, los, his)):
        cx = x0 + 9 + slot * (i + 0.5)
        y = y_of(val)
        parts.append(f'<rect x="{cx-barw/2:.1f}" y="{y:.1f}" width="{barw:.1f}" '
                     f'height="{top+plot_h-y:.1f}" fill="{color}" opacity="0.8"/>')
        parts.append(f'<line x1="{cx:.1f}" y1="{y_of(lo):.1f}" x2="{cx:.1f}" '
                     f'y2="{y_of(hi):.1f}" stroke="#222" stroke-width="1.2"/>')
        parts.append(f'<line x1="{cx-3:.1f}" y1="{y_of(lo):.1f}" x2="{cx+3:.1f}" '
                     f'y2="{y_of(lo):.1f}" stroke="#222"/>')
        parts.append(f'<line x1="{cx-3:.1f}" y1="{y_of(hi):.1f}" x2="{cx+3:.1f}" '
                     f'y2="{y_of(hi):.1f}" stroke="#222"/>')
        parts.append(f'<text transform="translate({cx:.1f},{top+plot_h+18}) rotate(-35)" '
                     f'text-anchor="end" font-family="sans-serif" font-size="10">{esc(lab)}</text>')
parts.append(f'<text x="{W/2}" y="{H-8}" text-anchor="middle" font-family="sans-serif" '
             'font-size="10">Source: out/w09-mirror-descent/basin_summary.tsv; exact null rates are in expected_rates.txt.</text>')
parts.append("</svg>")
path = os.path.join(OUT, "survivor_rates.svg")
with open(path, "w") as f:
    f.write("\n".join(parts))
print("wrote", path)
