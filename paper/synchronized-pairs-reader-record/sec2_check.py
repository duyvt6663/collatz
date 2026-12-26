# Independent check of Section 2 of "Synchronized pairs in the Collatz map" (review candidate 3): the population,
# the cutoff X, the quotas and Theorem 2.1, recomputed from the definitions at every deadline in a range.
# Also run on the map with 3v - 1, where 5 -> 7 -> 10 -> 5 never reaches 1, as a control of Corollary 2.2.
# Usage: python3 sec2_check.py <last deadline for 3v+1> <last deadline for 3v-1>
import sys
from fractions import Fraction as Fr
from math import sqrt, isqrt
import numpy as np

Q = Fr(17, 50); CC = Fr(501, 500)
CONST = 2 ** -1.5 + float(Q) * (1.5 * float(CC)) ** 1.5

def labels(sign, t, U):
    """values and odd counts at time t for every v in 1..U (index v), with T v = v/2 or (3v + sign)/2"""
    v = np.arange(U + 1, dtype=np.int64); v[0] = 1; j = np.zeros(U + 1, dtype=np.int64)
    for _ in range(t):
        odd = (v & 1) == 1
        v = np.where(odd, (3 * v + sign) >> 1, v >> 1); j += odd
    return v, j

def deadline(sign, t):
    floor_ = 2 if sign == 1 else 1                         # marked: value above the trivial cycle {1, 2} or {1}
    arrive = 4 if sign == 1 else 2                         # the only marked value whose next value is in it
    U = 1 << 12
    while True:
        val, odd = labels(sign, t, U)
        cnt = {}; C = 0; best = (0, 1); X = 0; hist = []
        for v in range(1, U + 1):
            if val[v] > floor_:
                key = (int(val[v]), int(odd[v])); n = cnt.get(key, 0); C += 2 * n + 1; cnt[key] = n + 1
            hist.append(C)
            if C * best[1] > best[0] * v ** 3: best = (C, v ** 3); X = v          # strict: the least maximizer
        if X and Fr(best[1], best[0]) <= U: break          # C(U)/U^3 <= 1/U, so nothing beyond X^3/C can win
        U *= 4
        if U > 1 << 26: return None
    C = hist[X - 1]; Y = (3 * X + sign) // 2; Z = (501 * Y) // 500
    if Z > U: val, odd = labels(sign, t, Z)
    def counts(top, cond=lambda v: True):
        d = {}
        for v in range(1, top + 1):
            if val[v] > floor_ and cond(v):
                key = (int(val[v]), int(odd[v])); d[key] = d.get(key, 0) + 1
        return d
    nX = counts(X); nZ = counts(Z); nH = counts(X // 2)
    res = 2 if sign == 1 else 1
    g = counts(Y, lambda v: v % 3 == res)
    assert sum(n * n for n in nX.values()) == C
    N = sum(nX.values()); A = sum(n for (z, _), n in nX.items() if z == arrive)
    r = {i: max(gi - Q * nZ.get(i, 0), 0) / (1 - Q) for i, gi in g.items()}
    R = sum(x * x for x in r.values())
    # the chain of the proof, each link separately
    rest = sum(n * n for (z, _), n in nX.items() if z != arrive)
    assert rest >= C - A * A
    lhs = sqrt(max(C - A * A, 0)); mid = sqrt(sum(n * n for n in nH.values())) + sqrt(sum(n * n for n in g.values()))
    end = sqrt(sum(n * n for n in nH.values())) + float(Q) * sqrt(sum(n * n for n in nZ.values())) + float(1 - Q) * sqrt(R)
    assert sqrt(rest) <= mid + 1e-9 and mid <= end + 1e-9
    assert sum(n * n for n in nH.values()) * X ** 3 <= C * (X // 2) ** 3 and sum(n * n for n in nZ.values()) * X ** 3 <= C * Z ** 3     # display (2.2)
    ok = sqrt(max(1 - Fr(A * A, C), 0)) <= CONST + float(1 - Q) * sqrt(R / C) + 1e-12
    assert ok
    if 1000000 * A * A <= 289 * C: assert R * 10000 > 9 * C                       # A <= 0.017 sqrt C implies R > 0.0009 C
    return dict(t=t, X=X, N=N, C=C, A=A, R=R, U=U)

for sign, last in ((1, int(sys.argv[1])), (-1, int(sys.argv[2]))):
    name = "3v+1" if sign == 1 else "3v-1"
    print(f"== map with {name}: deadline, X, N, C, arrivals A, A^2/C, R/C")
    small = 0; rows = 0
    for t in range(last + 1):
        d = deadline(sign, t)
        if d is None: print(f"   t = {t}: cutoff beyond 2^26, stopped"); break
        rows += 1; rc = d['R'] / d['C']; small += rc <= Fr(9, 10000)
        if t <= 3 or t % 10 == 0 or t in (17, 28, 72) or t == last:
            print(f"   t = {t:3d}: X = {d['X']:6d}, N = {d['N']:6d}, C = {d['C']:8d}, A = {d['A']:5d}, A^2/C = {d['A'] ** 2 / d['C']:.4f}, R/C = {float(rc):.5f}")
    print(f"   Theorem 2.1 holds at all {rows} deadlines, link by link; deadlines with R <= 0.0009 C: {small}")
