#!/usr/bin/env python3
"""N156 review: every explicit constant in N156, recomputed (floats are enough; margins are wide)."""
import math
q = math.log(2)/math.log(3); r = 1 - q
h = -q*math.log(q) - r*math.log(r); beta = h/math.log(2); mu = 2*q - 1
print(f"q={q:.6f} r={r:.6f} h={h:.6f} beta={beta:.6f} 2q-1={mu:.6f} (>0.26: {mu>0.26})")
# heights
print(f"d_j <= 7R/ln3 = {7/math.log(3):.4f} R  (claim 8R)")
print(f"|z_j| <= x * 2*exp(5R-b)/3 <= (2/3) e^(8R)  (claim e^(10R))")
print(f"d=0 run: v2(z) <= log2|z| <= 10R/ln2 = {10/math.log(2):.4f} R  (claim < 15R)")
# initial pairs: d0 in [-R, 8R], z0 in 3^-ceil(R) Z, |z0| <= e^{10R}
for R in (10, 100, 1000, 10**4):
    lnpairs = math.log(9*R + 2) + math.log(2) + 10*R + math.ceil(R)*math.log(3) + 1e-9
    print(f"   R={R}: ln(#initial pairs) <= {lnpairs/R:.4f} R  (claim 15R)")
# Hoeffding for the disagreement walk
for R in (10, 100, 10**4, 10**6):
    M = math.ceil(2000*R)
    ex = M*(mu - 9*R/M)**2/2
    print(f"   R={R}: M(2q-1-9R/M)^2/2 = {ex/R:.3f} R  (claim >= 60R)")
# moment bound for the excess
mom = (1-q)/(1-4*q/3)
print(f"E (4/3)^X <= (1-q)/(1-4q/3) = {mom:.6f} (< 3);  ln[3^(M+1)(4/3)^(-10M)]/M -> {math.log(3)-10*math.log(4/3):.4f} (M = 2000R: about {2000*(math.log(3)-10*math.log(4/3)):.0f} R, claim <= -60R)")
# length budget
def budget(R):
    M = math.ceil(2000*R)
    v = 2 + math.log2(8*R + M)
    return M + 10*M + (M+1)*v + 15*R*(M+1)   # disagreements + excess + v per d!=0 run + 15R per d=0 run (runs <= M+1 split between types: crude sum)
for R in (2, 3, 5, 10, 100, 1000):
    print(f"   R={R}: crude total positions {budget(R):.4g} vs 40000R^2 = {40000*R*R:.4g}  -> {'ok' if budget(R) < 40000*R*R else 'not yet'}")
# transfer
c = math.log(q/r)/math.log(3)
print(f"ln(q/r)/ln3 = {c:.4f}; word log-prob >= -lnN - (3 beta + 7c) R - h = -lnN - {3*beta + 7*c:.4f} R - {h:.3f}  (claim >= -lnN - 8R)")
print(f"exceptional retained dates <= e^(15R) * 2e^(-60R) * N e^(8R) = 2N e^(-37R)")
# scales
print(f"range (lnN)^(1/3) <= R <= sqrt(lnN)/1000 is non-empty iff lnN >= 1000^6 = {1000**6:.1e}")
print(f"N152 forces R >= (2.4644 - o(1)) (lnN)^(1/3), so the range is non-empty in the useful sense iff lnN >= (2464.4)^6 = {2464.4**6:.2e}")
print(f"k = (b+3R)/ln2 ~ lnN/(beta ln2) = {1/(beta*math.log(2)):.4f} lnN;  40000 R^2 <= 0.04 lnN at R = sqrt(lnN)/1000;  "
      f"largest c with 40000 (c sqrt lnN)^2 < k: c < {math.sqrt(1/(beta*math.log(2))/40000):.5f} = 1/{1/math.sqrt(1/(beta*math.log(2))/40000):.0f}")
print(f"4 beta = {4*beta:.4f} > 2, so the low-height bad dates cost O(N e^(-(4beta-1)R)) = O(N e^(-{4*beta-1:.2f}R)) after multiplying by L+1")
