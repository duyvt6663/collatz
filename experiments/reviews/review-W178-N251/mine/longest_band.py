"""Longest prefix of a real orbit inside a factor-three band A rho^j <= y_j < 3 A rho^j + 1/2,
A>0 and rho>=1 free (W178's hypothesis), for every start 2 <= x < 2^16, both maps.
Reports, per bit length h of x, the longest such prefix N and N/log2(x).  Exact: float ranking,
borderline cases re-decided with tie_switch.feasible (90-digit logs + exact powers).
Also checks W178's sharpness example x = 2^H - 1 (N >= H) for H <= 40.
"""
import math, sys
from fractions import Fraction as Fr
from tie_switch import feasible

C = Fr(1, 2); L3 = math.log(3)
def step(y, s): return (3*y + s)//2 if y & 1 else y//2

def longest(x, s, cap=400):
    ys = [x]; fy = [math.log(x)]; fyc = [math.log(x - 0.5)]
    Lm, Um = -1e300, 1e300
    while len(ys) <= cap:
        y = step(ys[-1], s)
        if y <= 0: break
        k = len(ys)
        fk = math.log(y); fkc = math.log(y - 0.5)
        nl = max([(fkc - L3 - fy[b])/(k - b) for b in range(k)], default=-1e300)
        nu = min([(L3 + fk - fyc[a])/(k - a) for a in range(k)], default=1e300)
        L2, U2 = max(Lm, nl), min(Um, nu)
        marg = U2 - max(L2, 0.0)
        ok = marg > 1e-9 if abs(marg) > 1e-9 else feasible(ys + [y], C, False)
        if not ok: break
        ys.append(y); fy.append(fk); fyc.append(fkc); Lm, Um = L2, U2
    return len(ys) - 1

if __name__ == '__main__':
    HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    for s in (1, -1):
        print('map 3x%s1 (shortcut), strict band, c = 1/2' % ('+' if s == 1 else '-'))
        best = {}
        capped = []
        for x in range(2, 1 << HMAX):
            n = longest(x, s)
            if n >= 400: capped.append(x); continue
            h = x.bit_length()
            if h not in best or n > best[h][0]: best[h] = (n, x)
        for h in sorted(best):
            n, x = best[h]
            print('  h=%2d  max N=%3d at x=%d   N/log2(x)=%.3f' % (h, n, x, n/math.log2(x)))
        print('  starts reaching the 400-step cap (cycles):', capped[:20], 'count', len(capped))
    print('sharpness x=2^H-1 (3x+1):', all(longest((1 << H) - 1, 1) >= H for H in range(2, 41)),
          [(H, longest((1 << H) - 1, 1)) for H in (10, 20, 30, 40)])
