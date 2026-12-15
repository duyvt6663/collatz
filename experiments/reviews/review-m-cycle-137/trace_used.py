"""Referee: which grid entries does the M-row proof actually use? (imports indep_certificate)"""
import sys
from fractions import Fraction as F
from math import floor, ceil
import indep_certificate as ic

def capacity_traced(grid, H, T=140):
    f = [F(0)]; choice = [None]
    for t in range(1, T + 1):
        best = None
        for r in range(1, min(t, 5) + 1):
            i = t - r
            Y = H - i + ic.G_HI * f[i] + F(i, 2**71)
            if r == 1:
                b, key = floor(Y), (1, None)
            else:
                need = ceil(Y)
                vals = [(b, n) for (rr, n), b in grid.items() if rr == r and n >= need]
                if not vals: continue
                b, n = min(vals)
                key = (r, n)
            if best is None or f[i] + b < best[0]: best = (f[i] + b, i, key)
        f.append(best[0]); choice.append(best)
    g = f[:]
    arg = list(range(len(f)))
    for t in range(1, len(f)):
        if g[t - 1] > g[t]: g[t] = g[t - 1]; arg[t] = arg[t - 1]
    return g, arg, choice

def used(grid, M):
    Hs = [*range(72, 101), 110, 120, 140, 160, 190, 220]
    caps = {H: capacity_traced(grid, H) for H in Hs}
    out = set()
    for a, b in zip(ic.CUTS, ic.CUTS[1:]):
        hs = [71] * M; which = [None] * M
        for H in Hs:
            g = caps[H][0]
            for j in range(1, M + 1):
                if g[M - j + 1] + (j - 1) * g[M // 2] < a and H > hs[j - 1]:
                    hs[j - 1] = H; which[j - 1] = (H, j)
        for w in which:
            if not w: continue
            H, j = w
            g, arg, choice = caps[H]
            for t in {M - j + 1, M // 2}:
                t = arg[t]
                while t > 0:
                    _, i, key = choice[t]
                    if key[0] > 1: out.add(key)
                    t = i
    return sorted(out)

if __name__ == '__main__':
    grid = ic.load(sys.argv[1])
    if len(sys.argv) > 3:
        for k, v in ic.load(sys.argv[3]).items(): grid[k] = min(v, grid.get(k, v))
    M = int(sys.argv[2])
    u = used(grid, M)
    print(len(u), 'entries used:', u)
