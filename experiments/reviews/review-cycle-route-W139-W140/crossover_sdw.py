#!/usr/bin/env python3
"""Where could W139/W140 beat Simons-de Weger Theorem 3(d)?  (decimal, 60 digits)

Simons-de Weger, Acta Arith. 117 (2005), Thm 3(d), for m >= 131,993,765:
    K < 15.108 m delta^m,  L < 8.8372 m delta^m,  delta = log2 3,  so with P = K + L
    ln P < m ln(delta) + ln m + ln(23.9452)          (ln delta = 0.4605754...)
(for 91 <= m <= 515,619 the constant is ln(1.4784+0.86480); irrelevant at the crossovers).

Each effective bound has the shape  ln P <= c_W * m + C_r  (lower-order ln m terms ignored, they
only move the crossover by a factor 1+o(1)). It beats SdW once (ln delta - c_W) m > C_r, so the
crossover is m* ~ C_r / (ln delta - c_W), minimised over r. Four readings:
  A  the documents' stated bound (1):        c_W = 6/r,          C_r = D^{72D^2} (W139), 2^{60D} (W140)
  B  the documents' own inequality chain:    c_W = 2 ln3 / r,    C_r = 2 (N+1) ln(2^{r+3} G) + small
  C  same proof, no halving step:            c_W = ln3 / r,      C_r = (N+1) ln(2^{r+3} G) + small
  D  C plus the sharp normal-batch factor 1 + 2 log2(3/2) instead of 3:  c_W = ln(1+2log2(3/2))/r
with N = D^{70 D^2}, G = D^10 (W139) and N = 2^{54 D}, G = D^20 (W140), D = 2r+2.
Output: log10 of the crossover m* for the best r.
"""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60
ln = lambda x: Dm(x).ln()
LN2, LN3 = ln(2), ln(3)
delta = LN3 / LN2
c_sdw = delta.ln()
log10 = lambda x: x.ln() / Dm(10).ln()

def logC(doc, reading, r):
    """natural log of C_r"""
    D = 2 * r + 2
    if reading == "A":
        return Dm(72 * D * D) * ln(D) if doc == "W139" else Dm(60 * D) * LN2
    lnN = Dm(70 * D * D) * ln(D) if doc == "W139" else Dm(54 * D) * LN2
    G = D**10 if doc == "W139" else D**20
    band = Dm(r + 3) * LN2 + ln(G)
    fac = 2 if reading == "B" else 1
    return lnN + ln(fac) + band.ln()

def coef(reading, r):
    if reading == "A": return Dm(6) / r
    if reading == "B": return 2 * LN3 / r
    if reading == "C": return LN3 / r
    return (1 + 2 * (ln(Dm(3) / 2) / LN2)).ln() / r

def best(doc, reading, rmax=60):
    rows = []
    for r in range(1, rmax + 1):
        gap = c_sdw - coef(reading, r)
        if gap <= 0:
            continue
        l10 = (logC(doc, reading, r) - gap.ln()) / Dm(10).ln()
        rows.append((l10, r, gap))
    rows.sort()
    return rows[0], rows[:3]

if __name__ == "__main__":
    print(f"ln(log2 3) = {c_sdw:.10f}")
    for doc in ("W139", "W140"):
        for reading in "ABCD":
            (l10, r, gap), top = best(doc, reading)
            print(f"{doc} reading {reading}: best r = {r} (gap {float(gap):.4f}), crossover m* ~ 10^{float(l10):.2f}"
                  f"   [next: " + ", ".join(f"r={rr}: 10^{float(x):.1f}" for x, rr, _ in top[1:]) + "]")
    # what the bounds say at today's frontier m = 92 (best r for reading A)
    m = 92
    sdw = c_sdw * m + ln(m) + ln(Dm("2.3432"))
    print(f"at m = 92: SdW gives ln P < {float(sdw):.2f} (P < 10^{float(sdw/Dm(10).ln()):.1f});"
          f" W140 (A, r=1) gives ln P <= 6*92 + 2^240 ~ 10^{float(240*LN2/Dm(10).ln()):.1f}")
