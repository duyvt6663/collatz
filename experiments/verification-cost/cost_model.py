#!/usr/bin/env python3
"""Cost model for extending the Collatz convergence verification (see ESTIMATE.md).

All inputs are named constants with their source. Run: python3 -I cost_model.py
"""
from math import log2

WU = 2 ** 40                      # Barina work unit (numbers), Barina 2025 p.7
FRONTIER = 2075                   # x 2^60, pcbarina json.php 2026-12-13 (claim C06)
TARGETS = {"a": 3781, "b": 28955, "c": 44247}   # x 2^60

# ---- Route L: Barina's linear GPU worker -----------------------------------------
# Seconds per 2^40 numbers on an RTX 2080 Ti (Barina 2025, Table 9 p.12: 4.2248 s;
# Table 6 p.11 best 4.0477 s; 2021 paper RTX 2080: 2^40/2.2e11 = 5.0 s; project page "5 s").
SEC_PER_WU_2080TI = {"low": 4.0477, "central": 4.2248, "high": 5.0}

# Relative integer throughput vs RTX 2080 Ti, modelled as SMs x boost clock (GHz), all at
# 64 INT32 multiply-adds per SM per clock (assumption; vendor spec values, not re-fetched).
SPEC = {  # name: (SMs, boost GHz)
    "RTX 2080 Ti": (68, 1.545),
    "RTX 3060": (28, 1.777),
    "RTX 3090": (82, 1.695),
    "RTX 4090": (128, 2.520),
    "RTX 5090": (170, 2.407),
    "H100 SXM": (132, 1.980),
}
def rel(gpu, ref="RTX 2080 Ti"):
    s, c = SPEC[gpu]; rs, rc = SPEC[ref]
    return (s * c) / (rs * rc)
# Uncertainty on the port to a new architecture (L2-resident 2^24 sieve could help; OpenCL
# 128-bit emulation / ctz throughput could hurt): speed multiplier on the spec ratio.
ARCH_FACTOR = {"low": 1.3, "central": 1.0, "high": 0.7}

# ---- Route A: Angeltveit 2026 (arXiv:2602.10466, s1.1), verifies all n < 2^N from 0 -----
# RTX 3060 measured: 2^60 in 24.4 h; author's estimate for 2^72: ~8 years on an RTX 3060.
H3060_2P60 = 24.4
PER_BIT = {"low": 1.89, "central": 1.942, "high": 2.0}   # 1.89 = (87840/3636)^(1/5) measured 2^55->2^60;
                                                         # 1.942 reproduces the author's 8-year 2^72 estimate
A_ARCH = {"low": 1.25, "central": 1.0, "high": 0.6}      # same idea as ARCH_FACTOR, on the 3060 -> GPU ratio

PRICE = {  # USD per GPU-hour, fetched 2026-12-13 (see ESTIMATE.md for pages)
    "RTX 4090 community (RunPod)": ("RTX 4090", 0.34),
    "RTX 4090 secure (RunPod)": ("RTX 4090", 0.89),
    "RTX 5090 community (RunPod)": ("RTX 5090", 0.69),
    "H100 SXM spot (AWS p5, Vantage)": ("H100 SXM", 27.702 / 8),
    "H100 SXM on-demand (RunPod)": ("H100 SXM", 4.39),
    "H100 SXM on-demand (AWS p5)": ("H100 SXM", 55.04 / 8),
}

def route_L_hours(target, gpu, case):
    wus = (TARGETS[target] - FRONTIER) * 2 ** 20
    sec = SEC_PER_WU_2080TI[case] / (rel(gpu) * ARCH_FACTOR[case])
    return wus, wus * sec / 3600

def route_A_hours(target, gpu, case, ceil_pow2=True):
    x_log2 = 60 + log2(TARGETS[target])
    n = int(-(-x_log2 // 1)) if ceil_pow2 else x_log2
    h3060 = H3060_2P60 * PER_BIT[case] ** (n - 60)
    return n, h3060 / (rel(gpu, "RTX 3060") * A_ARCH[case])

def fmt_h(h):
    return f"{h/1e6:.2f}M" if h >= 1e6 else (f"{h/1e3:.1f}k" if h >= 1e3 else f"{h:.0f}")

def fmt_usd(x):
    return f"${x/1e6:.2f}M" if x >= 1e6 else (f"${x/1e3:.1f}k" if x >= 1e3 else f"${x:.0f}")

def wall(h, n):
    d = h / n / 24
    return f"{d/365.25:.1f} y" if d >= 365.25 else f"{d:.0f} d"

if __name__ == "__main__":
    print("GPU integer-throughput ratios (SMs x clock):")
    for g in SPEC:
        print(f"  {g}: {rel(g):.2f}x RTX 2080 Ti, {rel(g, 'RTX 3060'):.2f}x RTX 3060")
    print()
    for t in TARGETS:
        wus = (TARGETS[t] - FRONTIER) * 2 ** 20
        print(f"Target ({t}) X = {TARGETS[t]}*2^60 = 2^{60+log2(TARGETS[t]):.2f}: extra numbers "
              f"{wus*WU:.3e} = {wus:.3e} work units of 2^40")
        for case in ("low", "central", "high"):
            for gpu in ("RTX 4090", "RTX 5090", "H100 SXM"):
                _, h = route_L_hours(t, gpu, case)
                print(f"  L {case:7s} {gpu:9s} {fmt_h(h):>8s} GPU-h  wall 8/64/512: "
                      f"{wall(h,8)}, {wall(h,64)}, {wall(h,512)}")
        for case in ("low", "central", "high"):
            for gpu in ("RTX 4090", "RTX 5090", "H100 SXM"):
                n, h = route_A_hours(t, gpu, case)
                n2, h2 = route_A_hours(t, gpu, case, ceil_pow2=False)
                print(f"  A {case:7s} {gpu:9s} to 2^{n}: {fmt_h(h):>8s} GPU-h (exact X: {fmt_h(h2)})  "
                      f"wall 8/64/512: {wall(h,8)}, {wall(h,64)}, {wall(h,512)}")
        print("  costs (central hours):")
        for name, (gpu, p) in PRICE.items():
            _, hl = route_L_hours(t, gpu, "central")
            _, ha = route_A_hours(t, gpu, "central")
            print(f"    {name:34s} ${p:.2f}/h  L {fmt_usd(hl*p):>9s}   A {fmt_usd(ha*p):>8s}")
        # low/central/high envelope: low = optimistic hours x cheapest price, high = pessimistic x dearest
        for route, fn in (("L", route_L_hours), ("A", route_A_hours)):
            lo = fn(t, "RTX 4090", "low")[1] * 0.34
            ce = fn(t, "RTX 4090", "central")[1] * 0.34
            hi = fn(t, "H100 SXM", "high")[1] * 55.04 / 8
            hi4090 = fn(t, "RTX 4090", "high")[1] * 0.89
            print(f"  envelope {route}: low {fmt_usd(lo)}  central {fmt_usd(ce)}  "
                  f"high {fmt_usd(hi4090)} (4090 secure) / {fmt_usd(hi)} (H100 AWS on-demand)")
        print()
    # Reference: what Barina's own fleet would take
    for t in TARGETS:
        wus = (TARGETS[t] - FRONTIER) * 2 ** 20
        print(f"Barina fleet for ({t}): at 66.05 WU/s (Table 3 peak) {wus/66.05/86400/365.25:.1f} y; "
              f"at 10 WU/s (2024-09..2025-11 average) {wus/10/86400/365.25:.1f} y")
