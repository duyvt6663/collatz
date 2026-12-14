# W126 pair-recursion checks (both signs s=+1 for 3n+1, s=-1 for 3n-1).
# (a) closed form quoted by collatz-solver-2:
#       2^h z_end = 3^{a_x} z_start + s*(C_actual - 3^{d_end} C_rival),  C(W)=sum_j W_j 2^j 3^{#ones after j}
#     for formal (d,z) pairs with odd-denominator z, including runs through a meeting (0,0).
# (b) realization: x any integer, y = x - z with d=0: the signed-integer orbits of x,y reproduce the formal
#     comparison (A_j = parity of y_j, z_j = x_j - 3^{d_j} y_j).
# (c) scheduling of W126's tests on simulated formal comparisons: run length = v2(z) at a d=0 run start,
#     z_out = 3^a u, test i+1 starts after mask i ends, masks disjoint; count long runs left untested at k.
import random
from fractions import Fraction as F
from math import log
q = log(2)/log(3)
def par(x): return x.numerator % 2
def step(d, z, B, s):
    A = (B - par(z)) % 2
    d2 = d + B - A
    z2 = (3**B * z + s*B - s*F(3)**d2 * A) / 2
    return d2, z2, A
def Cw(W):
    tot = 0
    for j, b in enumerate(W):
        if b: tot += 2**j * 3**sum(W[j+1:])
    return tot
def check_a(s, rnd, trials=4000):
    met = 0
    for _ in range(trials):
        h = rnd.randrange(1, 14); d0 = rnd.randrange(-6, 7)
        den = 3**rnd.randrange(0, 5)
        z0 = F(rnd.randrange(-10**5, 10**5), den)
        if rnd.random() < 0.2: d0, z0 = 0, F(rnd.choice([-2,2])*rnd.randrange(0,40))  # near-meeting starts
        Bw = [1 if rnd.random() < q else 0 for _ in range(h)]
        d, z, Aw = d0, z0, []
        for B in Bw:
            if d == 0 and z == 0: met += 1
            d, z, A = step(d, z, B, s); Aw.append(A)
        ax = sum(Bw)
        lhs = 2**h * z
        rhs = 3**ax * z0 + s*(Cw(Bw) - F(3)**d * Cw(Aw))
        assert lhs == rhs, (s, d0, z0, Bw)
        assert d == d0 + sum(Bw) - sum(Aw)
    return met
def T(x, s): return x//2 if x % 2 == 0 else (3*x + s)//2
def check_b(s, rnd, trials=4000):
    for _ in range(trials):
        x = rnd.randrange(-10**9, 10**9); z = rnd.randrange(-10**6, 10**6)
        if rnd.random() < 0.1: z = 0
        y = x - z; d, zz = 0, F(z)
        for _ in range(rnd.randrange(1, 40)):
            B = x % 2
            d, zz, A = step(d, zz, B, s)
            assert A == y % 2
            x, y = T(x, s), T(y, s)
            assert zz == x - F(3)**d * y
def v2(z):
    n = z.numerator; v = 0
    if n == 0: return 10**9
    while n % 2 == 0: n //= 2; v += 1
    return v
def check_c(s, rnd, trials=20000, h=3, longmin=4, k=60):
    stats = dict(runs=0, long=0, tests=0, immediate_reentry=0, max_untested_long=0, untested2=0, overlaps=0)
    for _ in range(trials):
        d = rnd.randrange(-4, 5); z = F(rnd.randrange(-10**6, 10**6) * 2**rnd.randrange(0, 12), 3**rnd.randrange(0, 3))
        if d >= 0 and z.denominator != 1: z = F(z.numerator)
        pos = 0; prev_mask_end = -1; last_exit = None; untested = 0; tests = []
        runstart = (d == 0)
        while pos < k and not (d == 0 and z == 0):
            if d == 0 and runstart:
                stats['runs'] += 1
                l = v2(z); u = z / 2**l
                if last_exit is not None and pos == last_exit + 2: stats['immediate_reentry'] += 1
                ones = 0; p = pos
                for i in range(l):
                    if pos >= k: break
                    B = 1 if rnd.random() < q else 0
                    d, z, A = step(d, z, B, s); assert A == B and d == 0
                    ones += B; pos += 1
                truncated = pos >= k and pos < p + l
                if not truncated:
                    assert z == 3**ones * u and par(z) == 1     # exit value 3^a u, odd
                if l >= longmin:
                    stats['long'] += 1
                    e = p + l
                    if e + h <= k:                               # eligible: known at run start
                        ts = p + h
                        if ts < prev_mask_end: stats['overlaps'] += 1
                        tests.append((ts, e, e + h)); prev_mask_end = e + h
                    else:
                        untested += 1
                if not truncated: last_exit = pos
                runstart = False
                continue
            B = 1 if rnd.random() < q else 0
            dold = d
            d, z, A = step(d, z, B, s); pos += 1
            if A != B: runstart = True
        for (a1, b1, c1), (a2, b2, c2) in zip(tests, tests[1:]):
            assert a2 >= c1 and b2 >= c1            # next test and next mask start after this mask ends
        stats['tests'] += len(tests)
        stats['max_untested_long'] = max(stats['max_untested_long'], untested)
        stats['untested2'] += (untested >= 2)
    return stats
rnd = random.Random(2026)
for s in (+1, -1):
    m = check_a(s, rnd); check_b(s, rnd)
    print("sign %+d: (a) closed form holds on 4000 cases (%d passed through a meeting); (b) realization holds on 4000 orbits" % (s, m))
    for h, longmin, k in ((3, 4, 60), (2, 3, 40), (4, 5, 80)):
        print("   (c) h=%d long>=%d k=%d:" % (h, longmin, k), check_c(s, rnd, h=h, longmin=longmin, k=k))
