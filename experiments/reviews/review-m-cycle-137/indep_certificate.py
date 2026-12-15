"""Referee's independent check of the grouped exclusion (review-m-cycle-137).
Written from REPORT.md section 2, not from certificate.py.  Exact rationals throughout.
  delta = log2 3 is enclosed with Python's decimal module (correctly rounded ln at 140 digits).
  Lower bound for Lambda on K <= B: best upper approximation r/s of delta with s <= B,
  from the continued fraction of delta (semiconvergents), cross-checked by brute force for small B.
Usage: python3 indep_certificate.py rises_file [caps_file] [--allH]
  rises_file lines: r N B      caps_file lines: r N cap   (cycle-only caps S <= cap)
"""
import sys
from fractions import Fraction as F
from decimal import Decimal, getcontext
from math import floor, ceil

getcontext().prec = 140
EPS = F(1, 10**130)
ln2 = F(str(Decimal(2).ln())); ln3 = F(str(Decimal(3).ln()))
LN2_LO, LN2_HI = ln2 - EPS, ln2 + EPS
D_LO = (ln3 - EPS) / (ln2 + EPS); D_HI = (ln3 + EPS) / (ln2 - EPS)
G_HI = D_HI - 1
X = 2**71

def cf_terms(lo, hi, n=80):
    """partial quotients common to every number in [lo, hi]"""
    out = []
    for _ in range(n):
        a, b = floor(lo), floor(hi)
        if a != b: break
        out.append(a)
        lo, hi = lo - a, hi - a
        if lo == 0 or hi == 0: break
        lo, hi = 1 / hi, 1 / lo
    return out

CF = cf_terms(D_LO, D_HI)
assert len(CF) > 60

def best_upper(B):
    """(r, s) with r/s > delta, s <= B, minimising r - s*delta"""
    p0, q0, p1, q1 = 1, 0, CF[0], 1          # convergents p_{-1}/q_{-1}, p_0/q_0
    best = None
    for k in range(1, len(CF)):
        a = CF[k]
        # intermediate fractions (p0 + j p1)/(q0 + j q1), j = 1..a ; above delta when k is odd
        for j in range(1, a + 1):
            p, q = p0 + j * p1, q0 + j * q1
            if q > B: return best
            if F(p, q) > D_HI: best = (p, q)
            else: assert F(p, q) < D_LO
        p0, q0, p1, q1 = p1, q1, p0 + a * p1, q0 + a * q1
    raise RuntimeError('continued fraction too short')

def brute_upper(B):
    from math import isqrt
    best = None
    for s in range(1, B + 1):
        r = floor(s * D_HI) + 1
        assert F(r, s) > D_HI and F(r - 1, s) < D_LO
        v = r - s * D_LO
        if best is None or v < best[0]: best = (v, r, s)
    return best[1], best[2]

for B in (1, 2, 5, 12, 41, 53, 100, 306, 665, 1000, 5000, 15601, 31867, 50000):
    assert best_upper(B) == brute_upper(B), B

def load(path):
    d = {}
    for line in open(path):
        if not line.strip() or line.startswith('#'): continue
        r, n, b = map(int, line.split()[:3])
        d[r, n] = min(b, d.get((r, n), b))
    return d

def capacity(grid, H, T=140):
    """F[t]: bound on odd steps in t consecutive runs starting at a minimum of height x <= H"""
    f = [F(0)]
    for t in range(1, T + 1):
        best = None
        for r in range(1, min(t, 5) + 1):
            i = t - r
            Y = H - i + G_HI * f[i] + F(i, 2**71)          # height bound at the start of the window
            if r == 1:
                b = floor(Y)                                  # k <= x
            else:
                need = ceil(Y)
                vals = [b for (rr, n), b in grid.items() if rr == r and n >= need]
                if not vals: continue
                b = min(vals)
            cand = f[i] + b
            if best is None or cand < best: best = cand
        f.append(best)
    for t in range(1, len(f)):
        f[t] = max(f[t], f[t - 1])
    return f

def heights(caps, M, A):
    hs = [71] * M
    for H, f in caps:
        for j in range(1, M + 1):
            if f[M - j + 1] + (j - 1) * f[M // 2] < A and H > hs[j - 1]:
                hs[j - 1] = H
    return hs

CUTS = [1, 4640282259296926456, 27444133206411171953, 77692117359936589403,
        205632218873398596256, 7941964418702608664581, 10**32]

def rhin_ceiling():
    # n_min < m exp(13.3(0.46057 + ln K)) (SdW Cor. 13); x = log2(n+1); K <= x_min * G_m.
    # Check: for m <= 140 and K >= 10^32, G_140 * (log2(140) + 13.3*0.46057/ln2 + 13.3 log2 K + 1) < K.
    G = sum(D_HI**i for i in range(140))
    c = F(8) + F(133, 10) * F(46057, 100000) / LN2_LO + 1      # log2 140 < 8; +1 for n+1 slack
    K = 10**32; lg = 107                                       # log2(10^32) < 107
    assert 2**106 < K < 2**107
    assert G * (c + F(133, 10) * lg) < K
    # and (c + 13.3 log2 K)/K decreases for K >= 10^32 (derivative sign), trivially true
    return float(G * (c + F(133, 10) * lg))

def run(grid, Hs, Mmax=140):
    caps = [(H, capacity(grid, H)) for H in Hs]
    gaps = []
    for a, b in zip(CUTS, CUTS[1:]):
        r, s = best_upper(b - 1)
        gaps.append((a, b - 1, (r - s * D_HI) * LN2_LO))
    def closed(M):
        rows = []
        for a, b, g in gaps:
            hs = heights(caps, M, a)
            up = sum(F(1, 2**h) for h in hs)
            rows.append((a, b, float(g * X), float(up * X), up < g))
        return rows
    best = None
    for M in range(92, Mmax + 1):
        if all(row[4] for row in closed(M)): best = M
        else: break
    return best, closed(best), closed(best + 1), caps

if __name__ == '__main__':
    grid = load(sys.argv[1])
    if len(sys.argv) > 2 and not sys.argv[2].startswith('--'):
        for k, v in load(sys.argv[2]).items():
            grid[k] = min(v, grid.get(k, v))
    allH = '--allH' in sys.argv
    Hs = list(range(72, 301)) if allH else [*range(72, 101), 110, 120, 140, 160, 190, 220]
    print('Rhin ceiling check: G_140*(...) at K=1e32 is', '%.3g' % rhin_ceiling(), '< 1e32')
    M, ok, nxt, caps = run(grid, Hs)
    print('excluded through m =', M, '(so m >=', M + 1, ')')
    for a, b, lo, up, c in ok: print('  M=%d  K in [%d, %d]  X*Lambda > %.6g  X*Lambda < %.6g  %s' % (M, a, b, lo, up, 'closed' if c else 'OPEN'))
    for a, b, lo, up, c in nxt: print('  M=%d  K in [%d, %d]  X*Lambda > %.6g  X*Lambda < %.6g  %s' % (M + 1, a, b, lo, up, 'closed' if c else 'OPEN'))
    d = dict(caps)
    if 74 in d: print('  F_74(111) =', d[74][111], ' F_74(128) =', d[74][128])
