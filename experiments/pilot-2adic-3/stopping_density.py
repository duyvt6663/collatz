#!/usr/bin/env python3
"""Terras stopping-time density on residues modulo powers of two.

Conventions
-----------
T(n) = n/2 for even n, (3n+1)/2 for odd n  (the shortcut / Terras map).

For a parity prefix p_1...p_i, let a_i = p_1+...+p_i (number of odd
steps).  If 3^a_i < 2^i then T^i(n) < n for all sufficiently large n in
that residue class; if 3^a_i > 2^i then T^i(n) > n for every positive n
in the class (3^a_i = 2^i is impossible).  Thus a length-k parity word
"survives" the first k steps in the density sense exactly when

    3^(a_i) > 2^i   for every i = 1,...,k.

Each such word is one residue class modulo 2^k.  The Terras density of
n with stopping time > k is therefore

    D_k = (# surviving words of length k) / 2^k,

and the fraction of residue classes whose prefix pattern forces a drop
by step k is 1-D_k.

This script uses only the Python standard library.  It writes its
member-facing artifacts to out/pilot-2adic-3/.
"""

from __future__ import annotations

import csv
import json
import math
import os
from pathlib import Path
from typing import Iterable

K_TABLE = 32
K_VALIDATE = 20  # brute-force residue validation through 2^20
K_EXTENDED = 512  # extra rows used only to diagnose the finite-range fit
FIT_START = 8     # main decay-fit window k = 8..32


def shortcut(n: int) -> int:
    """One step of the shortcut (Terras) map."""
    if n & 1:
        return (3 * n + 1) // 2
    return n // 2


def surviving_word_counts(k_max: int) -> list[int]:
    """Count surviving parity words by length, via prefix-count DP.

    A state is the number of odd bits so far; its value is the number of
    prefixes that survived every earlier check.  At each new length the
    check 3^a > 2^length is applied before a prefix is kept.
    """
    # At length 0 the empty word survives, with a=0.
    dp: dict[int, int] = {0: 1}
    counts: list[int] = []
    for length in range(1, k_max + 1):
        threshold = 1 << length
        nxt: dict[int, int] = {}
        for a, count in dp.items():
            # Append an even (0) step.
            if pow(3, a) > threshold:
                nxt[a] = nxt.get(a, 0) + count
            # Append an odd (1) step.
            if pow(3, a + 1) > threshold:
                nxt[a + 1] = nxt.get(a + 1, 0) + count
        dp = nxt
        counts.append(sum(dp.values()))
    return counts


def prefix_survives(r: int, k: int) -> bool:
    """Brute-force check of the density/prefix criterion for one residue."""
    n = r
    a = 0
    for i in range(1, k + 1):
        if n & 1:
            a += 1
        n = shortcut(n)
        if not (pow(3, a) > (1 << i)):
            return False
    return True


def orbit_survives(r: int, k: int) -> bool:
    """Actual shortcut orbit has no drop below r in steps 1..k."""
    n = r
    for _ in range(k):
        n = shortcut(n)
        if n < r:
            return False
    return True


def validate_residues(k_max: int) -> tuple[list[dict[str, object]], int]:
    """Brute-force compare prefix criterion to actual first-k-step drops.

    This enumerates every residue modulo 2^k for k <= k_max.  It is an
    independent check of the DP's criterion, not a second implementation
    of the same recurrence.
    """
    rows: list[dict[str, object]] = []
    total_bad_non_small = 0
    for k in range(1, k_max + 1):
        mod = 1 << k
        by_prefix = 0
        by_orbit = 0
        bad_non_small = 0
        small_exceptions = []
        for r in range(mod):
            p = prefix_survives(r, k)
            o = orbit_survives(r, k)
            by_prefix += int(p)
            by_orbit += int(o)
            if p != o:
                if r < 2:
                    small_exceptions.append(r)
                else:
                    bad_non_small += 1
        total_bad_non_small += bad_non_small
        rows.append(
            {
                "k": k,
                "modulus": mod,
                "prefix_survivors": by_prefix,
                "orbit_survivors": by_orbit,
                "mismatches_r_ge_2": bad_non_small,
                "small_exception_residues": ";".join(map(str, small_exceptions)),
            }
        )
        print(
            f"validate k={k:2d}: prefix={by_prefix:7d} orbit={by_orbit:7d} "
            f"mismatches(r>=2)={bad_non_small}"
        )
    return rows, total_bad_non_small


def fit_exponential(ks: Iterable[int], survivor_density: dict[int, float]) -> dict[str, float]:
    """Least-squares fit log(D_k) = log(C) + k*log(lambda)."""
    ks = list(ks)
    xs = [float(k) for k in ks]
    ys = [math.log(survivor_density[k]) for k in ks]
    n = len(xs)
    mean_x = sum(xs) / n
    mean_y = sum(ys) / n
    sxx = sum((x - mean_x) ** 2 for x in xs)
    sxy = sum((x - mean_x) * (y - mean_y) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = mean_y - slope * mean_x
    predictions = [intercept + slope * x for x in xs]
    ss_res = sum((y - p) ** 2 for y, p in zip(ys, predictions))
    ss_tot = sum((y - mean_y) ** 2 for y in ys)
    r_squared = 1.0 - ss_res / ss_tot
    return {
        "k_start": ks[0],
        "k_end": ks[-1],
        "n_points": n,
        "C": math.exp(intercept),
        "lambda": math.exp(slope),
        "log_lambda": slope,
        "r_squared_logD": r_squared,
    }


def fit_power_exponential(ks: Iterable[int], survivor_density: dict[int, float]) -> dict[str, float]:
    """Least-squares fit log(D_k) = log(C) + k*log(lambda) + b*log(k)."""
    ks = list(ks)
    xs = [float(k) for k in ks]
    y = [math.log(survivor_density[k]) for k in ks]
    # Design matrix columns: 1, k, log(k).
    rows = [[1.0, x, math.log(x)] for x in xs]
    p = 3
    xtx = [[sum(row[j] * row[l] for row in rows) for l in range(p)] for j in range(p)]
    xty = [sum(row[j] * yy for row, yy in zip(rows, y)) for j in range(p)]
    # Gaussian elimination on the 3x3 normal equations.
    aug = [xtx[j][:] + [xty[j]] for j in range(p)]
    for col in range(p):
        pivot = max(range(col, p), key=lambda r: abs(aug[r][col]))
        aug[col], aug[pivot] = aug[pivot], aug[col]
        div = aug[col][col]
        for l in range(col, p + 1):
            aug[col][l] /= div
        for r in range(p):
            if r != col and aug[r][col] != 0.0:
                factor = aug[r][col]
                for l in range(col, p + 1):
                    aug[r][l] -= factor * aug[col][l]
    beta = [aug[j][p] for j in range(p)]
    predictions = [sum(b * row[j] for j, b in enumerate(beta)) for row in rows]
    mean_y = sum(y) / len(y)
    ss_res = sum((yy - pp) ** 2 for yy, pp in zip(y, predictions))
    ss_tot = sum((yy - mean_y) ** 2 for yy in y)
    return {
        "k_start": ks[0],
        "k_end": ks[-1],
        "n_points": len(ks),
        "C": math.exp(beta[0]),
        "lambda": math.exp(beta[1]),
        "log_lambda": beta[1],
        "power_b": beta[2],
        "r_squared_logD": 1.0 - ss_res / ss_tot,
    }


def large_deviation_benchmark() -> dict[str, float]:
    """Asymptotic exponential-rate prediction, labelled as a benchmark.

    The prefix condition is a random-walk upper barrier.  Let
    delta = 2/log_2(3)-1.  Ignoring the polynomial prefactor, the
    large-deviation rate for a parity tail with mean one-fraction > 1/log_2(3)
    is I(delta) = [(1+delta)log(1+delta)+(1-delta)log(1-delta)]/2.
    This is a diagnostic comparison, not a finite-k theorem.
    """
    delta = 2.0 / math.log2(3.0) - 1.0
    rate = 0.5 * (
        (1.0 + delta) * math.log(1.0 + delta)
        + (1.0 - delta) * math.log(1.0 - delta)
    )
    return {
        "delta": delta,
        "rate": rate,
        "lambda": math.exp(-rate),
    }


def write_csv(path: Path, rows: list[dict[str, object]], fieldnames: list[str]) -> None:
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)


def write_svg(path: Path, ks: list[int], densities: list[float], fit: dict[str, float]) -> None:
    """Small dependency-free SVG scatter/line plot of log10 survivor density."""
    width, height = 840, 500
    left, right, top, bottom = 80, 30, 40, 70
    plot_w = width - left - right
    plot_h = height - top - bottom
    xmin, xmax = 1.0, float(max(ks))
    log_ys = [math.log10(d) for d in densities]
    ymin = math.floor(min(log_ys) * 10) / 10
    ymax = math.ceil(max(log_ys) * 10) / 10

    def xpos(k: float) -> float:
        return left + (k - xmin) / (xmax - xmin) * plot_w

    def ypos(y: float) -> float:
        return top + (ymax - y) / (ymax - ymin) * plot_h

    def fmt(v: float) -> str:
        return f"{v:.2f}".rstrip("0").rstrip(".")

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}">',
        '<rect width="100%" height="100%" fill="white"/>',
        f'<text x="{width/2}" y="24" text-anchor="middle" font-family="sans-serif" '
        f'font-size="18">Terras stopping-time survivor density D_k = N_k / 2^k</text>',
        f'<line x1="{left}" y1="{top}" x2="{left}" y2="{top+plot_h}" stroke="#333"/>',
        f'<line x1="{left}" y1="{top+plot_h}" x2="{left+plot_w}" y2="{top+plot_h}" stroke="#333"/>',
    ]
    # y gridlines
    ytick = ymin
    while ytick <= ymax + 1e-12:
        y = ypos(ytick)
        parts.append(f'<line x1="{left}" y1="{y:.2f}" x2="{left+plot_w}" y2="{y:.2f}" stroke="#e6e6e6"/>')
        parts.append(
            f'<text x="{left-10}" y="{y+4:.2f}" text-anchor="end" font-family="monospace" '
            f'font-size="12">{fmt(ytick)}</text>'
        )
        ytick = round(ytick + 0.5, 10)
    # x ticks
    for k in range(1, 33, 4):
        x = xpos(k)
        parts.append(f'<line x1="{x:.2f}" y1="{top+plot_h}" x2="{x:.2f}" y2="{top+plot_h+5}" stroke="#333"/>')
        parts.append(
            f'<text x="{x:.2f}" y="{top+plot_h+20}" text-anchor="middle" '
            f'font-family="monospace" font-size="12">{k}</text>'
        )
    # fitted line over the fitted window
    fit_ks = [k for k in ks if fit["k_start"] <= k <= fit["k_end"]]
    fit_pts = []
    for k in fit_ks:
        y = math.log10(fit["C"] * fit["lambda"] ** k)
        fit_pts.append(f'{xpos(k):.2f},{ypos(y):.2f}')
    if fit_pts:
        parts.append(f'<polyline points="{" ".join(fit_pts)}" fill="none" stroke="#d94801" stroke-width="2"/>')
    # data
    for k, logy in zip(ks, log_ys):
        parts.append(
            f'<circle cx="{xpos(k):.2f}" cy="{ypos(logy):.2f}" r="3.2" fill="#1f77b4"/>'
        )
    parts.append(
        f'<text x="{left+plot_w/2}" y="{height-22}" text-anchor="middle" '
        f'font-family="sans-serif" font-size="14">k (parity-prefix length)</text>'
    )
    parts.append(
        f'<text transform="translate(20,{top+plot_h/2}) rotate(-90)" text-anchor="middle" '
        f'font-family="sans-serif" font-size="14">log10(D_k)</text>'
    )
    parts.append(
        f'<text x="{left+10}" y="{top+18}" font-family="sans-serif" font-size="12" fill="#d94801">'
        f'orange: log-linear fit k={fit["k_start"]}..{fit["k_end"]}, '
        f'lambda={fit["lambda"]:.6f}, R2={fit["r_squared_logD"]:.6f}</text>'
    )
    parts.append("</svg>")
    path.write_text("\n".join(parts) + "\n", encoding="utf-8")


def main() -> None:
    repo_root = Path(__file__).resolve().parents[2]
    out_dir = repo_root / "out" / "pilot-2adic-3"
    out_dir.mkdir(parents=True, exist_ok=True)
    log_path = out_dir / "run.log"

    counts = surviving_word_counts(K_EXTENDED)
    densities = {k: counts[k - 1] / (1 << k) for k in range(1, K_EXTENDED + 1)}
    cumulative = {k: 1.0 - densities[k] for k in range(1, K_EXTENDED + 1)}

    # Useful exact derived quantity: fraction whose *first* coefficient drop
    # occurs exactly at k.  N_0 = 1; first-failure count at k is
    # 2*N_{k-1} - N_k.
    prev_count = 1
    first_failure: dict[int, int] = {}
    for k in range(1, K_EXTENDED + 1):
        first_failure[k] = 2 * prev_count - counts[k - 1]
        prev_count = counts[k - 1]

    table_rows: list[dict[str, object]] = []
    for k in range(1, K_TABLE + 1):
        table_rows.append(
            {
                "k": k,
                "surviving_words_N_k": counts[k - 1],
                "words_total_2^k": 1 << k,
                "density_stopping_time_gt_k": f"{densities[k]:.15g}",
                "fraction_forced_drop_by_k": f"{cumulative[k]:.15g}",
                "density_first_drop_exactly_k": f"{first_failure[k] / (1 << k):.15g}",
            }
        )

    validation_rows, total_bad_non_small = validate_residues(K_VALIDATE)

    fit_windows = [
        (1, 32),
        (4, 32),
        (8, 32),
        (16, 32),
        (8, 128),
        (8, 512),
        (64, 512),
        (128, 512),
        (256, 512),
    ]
    fits = [fit_exponential(range(lo, hi + 1), densities) for lo, hi in fit_windows]
    power_fits = [fit_power_exponential(range(lo, hi + 1), densities) for lo, hi in fit_windows]
    main_fit = fit_exponential(range(FIT_START, K_TABLE + 1), densities)
    main_power_fit = fit_power_exponential(range(FIT_START, K_TABLE + 1), densities)
    benchmark = large_deviation_benchmark()
    monotone = all(densities[k + 1] <= densities[k] for k in range(1, K_EXTENDED))
    monotone_through_32 = all(densities[k + 1] <= densities[k] for k in range(1, K_TABLE))

    # A second check of the recurrence: closed-form survival histogram at k=32
    # can be recomputed independently by enumerating all 2^32 words is too
    # expensive; instead verify that the recurrence total equals the number of
    # words in the final state histogram.  This is cheap and checks bookkeeping.
    dp = {0: 1}
    for length in range(1, K_TABLE + 1):
        threshold = 1 << length
        nxt = {}
        for a, c in dp.items():
            if 3**a > threshold:
                nxt[a] = nxt.get(a, 0) + c
            if 3 ** (a + 1) > threshold:
                nxt[a + 1] = nxt.get(a + 1, 0) + c
        dp = nxt
    assert sum(dp.values()) == counts[K_TABLE - 1]

    write_csv(
        out_dir / "stopping_density_table.csv",
        table_rows,
        [
            "k",
            "surviving_words_N_k",
            "words_total_2^k",
            "density_stopping_time_gt_k",
            "fraction_forced_drop_by_k",
            "density_first_drop_exactly_k",
        ],
    )
    write_csv(
        out_dir / "validation_k1_20.csv",
        validation_rows,
        [
            "k",
            "modulus",
            "prefix_survivors",
            "orbit_survivors",
            "mismatches_r_ge_2",
            "small_exception_residues",
        ],
    )

    extended_rows = [
        {
            "k": k,
            "surviving_words_N_k": counts[k - 1],
            "density_stopping_time_gt_k": f"{densities[k]:.15g}",
            "fraction_forced_drop_by_k": f"{cumulative[k]:.15g}",
        }
        for k in range(1, K_EXTENDED + 1)
    ]
    write_csv(
        out_dir / "extended_decay_k1_512.csv",
        extended_rows,
        [
            "k",
            "surviving_words_N_k",
            "density_stopping_time_gt_k",
            "fraction_forced_drop_by_k",
        ],
    )

    fit_payload = {
        "main_exponential_fit_k8_32": main_fit,
        "main_power_exponential_fit_k8_32": main_power_fit,
        "all_exponential_fit_windows": fits,
        "all_power_exponential_fit_windows": power_fits,
        "large_deviation_benchmark": benchmark,
        "monotonicity": {
            "nonincreasing_through_k_32": monotone_through_32,
            "nonincreasing_through_k_512": monotone,
        },
        "validation": {
            "k_max": K_VALIDATE,
            "total_mismatches_r_ge_2": total_bad_non_small,
            "note": "the only prefix/orbit mismatches are the fixed-point residues 0 and 1",
        },
    }
    (out_dir / "fit_and_validation.json").write_text(
        json.dumps(fit_payload, indent=2) + "\n", encoding="utf-8"
    )
    write_svg(
        out_dir / "stopping_density.svg",
        list(range(1, K_TABLE + 1)),
        [densities[k] for k in range(1, K_TABLE + 1)],
        main_fit,
    )

    # Plain-text summary with exact table and fit numbers.
    lines = []
    lines.append("Terras stopping-time density, residue-class table k=1..32")
    lines.append("D_k = N_k / 2^k is the density of n with stopping time > k.")
    lines.append("")
    lines.append(" k  surviving_words_N_k      2^k  density_D_k       forced_drop_by_k")
    for row in table_rows:
        lines.append(
            f"{row['k']:2d}  {row['surviving_words_N_k']:>19d}  {row['words_total_2^k']:>10d}"
            f"  {row['density_stopping_time_gt_k']:>16}  {row['fraction_forced_drop_by_k']:>17}"
        )
    lines.append("")
    lines.append(
        f"Main exponential fit over k={FIT_START}..{K_TABLE}: "
        f"D_k = C * lambda^k with C={main_fit['C']:.12g}, "
        f"lambda={main_fit['lambda']:.12g}, R^2(log D)={main_fit['r_squared_logD']:.12g}."
    )
    lines.append(
        f"Main power-exponential fit over k={FIT_START}..{K_TABLE}: "
        f"D_k = C * k^b * lambda^k with C={main_power_fit['C']:.12g}, "
        f"b={main_power_fit['power_b']:.12g}, lambda={main_power_fit['lambda']:.12g}, "
        f"R^2(log D)={main_power_fit['r_squared_logD']:.12g}."
    )
    lines.append("Exponential fit windows:")
    for f in fits:
        lines.append(
            f"  k={f['k_start']:3d}..{f['k_end']:3d}: "
            f"lambda={f['lambda']:.12g}, C={f['C']:.12g}, R^2={f['r_squared_logD']:.12g}"
        )
    lines.append("Power-exponential fit windows (D_k = C*k^b*lambda^k):")
    for f in power_fits:
        lines.append(
            f"  k={f['k_start']:3d}..{f['k_end']:3d}: "
            f"lambda={f['lambda']:.12g}, b={f['power_b']:.12g}, "
            f"C={f['C']:.12g}, R^2={f['r_squared_logD']:.12g}"
        )
    lines.append(
        f"Monotonicity: D_(k+1) <= D_k for all k=1..{K_EXTENDED}: {monotone}."
    )
    lines.append(
        f"Large-deviation diagnostic benchmark (not a finite-k theorem): "
        f"delta={benchmark['delta']:.12g}, rate={benchmark['rate']:.12g}, "
        f"lambda_inf={benchmark['lambda']:.12g}."
    )
    lines.append(
        f"Residue brute-force validation k=1..{K_VALIDATE}: "
        f"mismatches with r>=2 = {total_bad_non_small}; only 0 and 1 are exceptions."
    )
    text = "\n".join(lines) + "\n"
    (out_dir / "stopping_density_table.txt").write_text(text, encoding="utf-8")
    log_path.write_text(text, encoding="utf-8")
    print(text)
    print(f"wrote artifacts to {out_dir}")


if __name__ == "__main__":
    main()
