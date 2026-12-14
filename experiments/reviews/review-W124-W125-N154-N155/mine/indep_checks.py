#!/usr/bin/env python3
"""Independent referee checks for W124/N154 and W125/N155 (both signs).
sign=+1: Collatz shortcut T(x)=(3x+1)/2 or x/2.  sign=-1: mirror (3x-1)/2 or x/2.
Everything is exact integer/rational arithmetic; rivals found by inverse search are re-verified forward."""
import random, sys, math
from fractions import Fraction as F
from collections import defaultdict

def T(x, s):
    return (3*x+s)//2 if x & 1 else x//2

def preds(y, s):
    out = [2*y]
    if (2*y - s) % 3 == 0:
        u = (2*y - s)//3
        if u > 0 and u & 1:
            out.append(u)
    return out

def fwd(y, k, s):
    """state after k steps and odd count"""
    a = 0
    for _ in range(k):
        a += y & 1
        y = T(y, s)
    return y, a

def path(w, n, s):
    xs = [w]
    for _ in range(n):
        xs.append(T(xs[-1], s))
    return xs

def rival_layers(xs, e, s, depth):
    """layers[d] = {y: odd count} for first-meeting rivals of length d ending at xs[e]."""
    alt = [p for p in preds(xs[e], s) if p != xs[e-1]]
    layers = {}
    if not alt:
        return layers
    v = alt[0]
    cur = {v: v & 1}
    for d in range(1, depth+1):
        layers[d] = cur
        nxt = {}
        for y, a in cur.items():
            for p in preds(y, s):
                nxt[p] = a + (p & 1)
        cur = nxt
    return layers

def verify_rival(y, d, xs, e, s, a):
    z, c = fwd(y, d, s)
    assert z == xs[e] and c == a
    assert fwd(y, d-1, s)[0] != xs[e-1]

# ---------- 1. the W124 table, recomputed independently ----------
def A(xs, i, e):
    return sum(x & 1 for x in xs[i:e])

def table_row(w, e, extra=16):
    xs = path(w, e, +1)
    lay = rival_layers(xs, e, +1, e + extra)
    D0 = A(xs, 0, e) - max(lay[e].values())
    y = max(lay[e], key=lambda k: (lay[e][k], -k)); verify_rival(y, e, xs, e, +1, lay[e][y])
    h0 = None
    for d in range(1, e+extra+1):
        hit = [y for y, a in lay[d].items() if a == A(xs, 0, e)]
        if hit:
            verify_rival(hit[0], d, xs, e, +1, A(xs, 0, e))
            h0 = d - e; break
    return D0, h0

print('W124 table (D(0,e), h(0,e)):')
for w, e, claim in [(325791, 21, (3, 4)), (462751, 10, (3, 4)), (462751, 22, (4, 9))]:
    got = table_row(w, e)
    print(' ', w, e, got, 'claimed', claim, 'OK' if got == claim else 'MISMATCH')
    assert got == claim
xs = path(325791, 21, +1)
print('  x_6 =', xs[6], ' odd count of x_6..x_20 =', A(xs, 6, 21), ' 1236990 ->', fwd(1236990, 15, +1))

# ---------- 2. D(i,e) moves by at most one; up-crossings; the zero-crossing tie (both signs) ----------
def deficit_profile(xs, e, s):
    lay = rival_layers(xs, e, s, e)
    if not lay:
        return None
    prof = []
    for i in range(e):
        d = e - i
        M = max(lay[d].values())
        prof.append((A(xs, i, e) - M, M, lay[d]))
    return prof

def structural(sign, trials, seed):
    rng = random.Random(seed)
    stats = defaultdict(int)
    while stats['paths'] < trials:
        w = rng.randrange(10**8, 10**12)
        n = 22
        xs = path(w, n, sign)
        if len(set(xs)) != n+1:
            continue
        stats['paths'] += 1
        for e in range(1, n+1):
            prof = deficit_profile(xs, e, sign)
            if prof is None:
                continue
            stats['meetings'] += 1
            for i in range(1, e):
                Dn, Mn, _ = prof[i]       # date i
                Dp, Mp, layp = prof[i-1]  # date i-1 (one step back)
                assert abs(Dp - Dn) <= 1 and 0 <= Mp - Mn <= 1
                stats['steps'] += 1
                if Dp == Dn + 1:          # upward crossing in reverse
                    stats['up'] += 1
                    assert xs[i-1] & 1 and Mp == Mn
                    # doubling a maximiser from date i attains the max at i-1
                    ymax = [y for y, a in prof[i][2].items() if a == Mn]
                    assert any(layp.get(2*y) == Mp for y in ymax)
                    if Dn == -1 and Dp == 0:   # zero crossing: opposite-parity equal-count tie
                        y2 = 2*ymax[0]
                        verify_rival(y2, e-(i-1), xs, e, sign, A(xs, i-1, e))
                        assert y2 % 2 == 0 and xs[i-1] % 2 == 1
                        stats['ties'] += 1
    return dict(stats)

for sign in (+1, -1):
    print('structural sign', sign, structural(sign, 150, 7 + sign))

# ---------- 3. the W124 collision lemma at a larger toy scale, both comparisons, ALL rivals ----------
def collision(sign, trials, seed, n=34, L=5, R=6, hmax=4, Dmax=3):
    rng = random.Random(seed)
    worst = defaultdict(int); paths = 0; rivals = 0
    while paths < trials:
        w = rng.randrange(10**9, 10**13)
        xs = path(w, n, sign)
        if len(set(xs)) != n+1:
            continue
        paths += 1
        img_cnt = defaultdict(lambda: defaultdict(set))   # z -> t -> {(e,i)}  equal count
        img_tim = defaultdict(lambda: defaultdict(set))   # z -> t -> {(e,i)}  equal time
        for e in range(1, n-R+1):
            lay = rival_layers(xs, e, sign, e + hmax)
            if not lay:
                continue
            oddA = {A(xs, i, e): i for i in range(e) if xs[i] & 1}
            for d, layer in lay.items():
                if d <= L:
                    continue
                for y, a in layer.items():
                    z = fwd(y, L, sign)[0]
                    if a in oddA and d - (e - oddA[a]) <= hmax:
                        img_cnt[z][e-d].add((e, oddA[a])); rivals += 1
                    if d <= e and A(xs, e-d, e) - a <= Dmax:
                        img_tim[z][e-d].add((e, e-d)); rivals += 1
        for name, imgs, cap in (('count', img_cnt, L+1), ('time', img_tim, 1)):
            for z, g in imgs.items():
                ts = sorted(g)
                assert all(b - a > R for a, b in zip(ts, ts[1:])), (name, z, ts)
                for t, pairs in g.items():
                    assert len({e for e, i in pairs}) == 1
                    assert len(pairs) <= cap
                    worst[name] = max(worst[name], len(pairs))
                worst[name+'_tdates'] = max(worst[name+'_tdates'], len(ts))
    return paths, rivals, dict(worst)

for sign in (+1, -1):
    print('collision lemma sign', sign, collision(sign, 60, 11 + sign))

# ---------- 4. W125: one chosen rival per date; multiplicity of T^L images is at most L ----------
def w125_mult(sign, w, n, L, depth):
    xs = path(w, n, sign)
    assert len(set(xs)) == n+1
    pos = {x: k for k, x in enumerate(xs)}
    per_image = defaultdict(set); per_image_all = defaultdict(set)
    for e in range(1, n+1):
        lay = rival_layers(xs, e, sign, depth)
        best = None
        for d, layer in lay.items():
            for y, a in layer.items():
                # ratio P_s(y)/P_e(w) = 3^(a-A_e)/2^(s-e); exact rational
                r = F(3**a, 2**d)
                if best is None or r > best[0]:
                    best = (r, y, d)
                z = fwd(y, L, sign)[0]
                per_image_all[z].add(e)
        if best:
            per_image[fwd(best[1], L, sign)[0]].add(e)
    return max(map(len, per_image.values())), max(map(len, per_image_all.values()))

# a long nonrepeating stretch: 2^61-1 takes many steps before reaching 1
w = 2**61 - 1
for L in (3, 5, 8):
    print('W125 multiplicity (chosen, all rivals) for L =', L, ':', w125_mult(+1, w, 60, L, 18), ' bound L =', L)
for L in (3, 5):
    print('W125 multiplicity mirror L =', L, ':', w125_mult(-1, 3**30 + 2, 50, L, 16))

# W125 exact finite multiplier identity: x_e = P_e(w) w prod(1+s/(3x)) = P_s(y) y prod(1+s/(3T^j y))
def corrected(y, k, s):
    v = F(y)
    for _ in range(k):
        if y & 1:
            v *= F(3, 2) * (1 + F(s, 3*y))
        else:
            v /= 2
        y = T(y, s)
    return v, y
cnt = 0
for sign in (+1, -1):
    xs = path(10**9 + 7 if sign > 0 else 10**9 + 9, 30, sign)
    for e in range(1, 31):
        for d, layer in rival_layers(xs, e, sign, 12).items():
            for y in layer:
                v, z = corrected(y, d, sign)
                assert v == z == xs[e]; cnt += 1
print('exact multiplier identity checked on', cnt, 'rival paths (both signs)')

# W125 needs nonrepetition: on a cycle the first-meeting date is not unique.
for sign, cyc_start in ((+1, 1), (-1, 5), (-1, 17)):
    xs = path(cyc_start, 40, sign)
    dates = [e for e in range(1, 41) if any(p != xs[e-1] for p in preds(xs[e], sign)) and xs[e] == xs[ [k for k in range(1,41) if any(p != xs[k-1] for p in preds(xs[k], sign))][0] ]]
    print('cycle', sign, cyc_start, 'period states', sorted(set(xs)), 'one alternative ancestor meets at dates', dates[:6], '...')

# ---------- 5. W124 'unit mod 3' ancestry: among 4 consecutive inverse gap lengths one gives a unit ----------
for sign in (+1, -1):
    ok = True
    for v in range(1, 9*64):
        if v % 3 == 0:
            continue
        for b0 in range(1, 13):
            units = [b for b in range(b0, b0+4) if (2**b*v - sign) % 3 == 0 and ((2**b*v - sign)//3) % 3 != 0]
            ok &= len(units) >= 1
    print('unit predecessor within 4 gap lengths, sign', sign, ok)
    assert ok
