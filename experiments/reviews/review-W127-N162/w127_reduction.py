# Independent check of the combinatorial steps of W127 on three maps:
#   +1: Collatz shortcut (3x+1)/2 ; -1: the 3x-1 mirror (3x-1)/2 ; 5x+1 shortcut (many orbits look divergent).
# Paths are taken up to their first repeat (or a horizon), so every tested segment is nonrepeating.
import random
from fractions import Fraction
random.seed(20261214)
C = 2**512

def mk(m, c):
    def T(x): return x//2 if x % 2 == 0 else (m*x+c)//2
    return T

def path(T, x, horizon):
    seen = {}; out = []
    while x not in seen and len(out) < horizon:
        seen[x] = len(out); out.append(x); x = T(x)
    return out, seen

def mult(T, m, x, n):
    A = 0
    for _ in range(n):
        A += x & 1; x = T(x)
    return Fraction(m**A, 2**n)

def first_pair(pa, pb, ib):
    for e, x in enumerate(pa):
        if x in ib: return e, ib[x]
    return None

stats = {}
def check(name, m, c, seeds, horizon, pairs):
    T = mk(m, c)
    st = dict(pairs=0, meet=0, e0=0, s0=0, both=0, backtrack_ok=0, unique_new_ok=0, fork_ok=0, ratio_ok=0, timezero_ab=0)
    for _ in range(pairs):
        a = random.choice(seeds)
        # b: half random, half chosen on a's path or with a on b's path (time-zero cases)
        pa, ia = path(T, a, horizon)
        mode = random.random()
        if mode < 0.25: b = random.choice(pa)                       # s = 0 (b on a's path), includes b = a
        elif mode < 0.4:
            b = a
            for _ in range(random.randint(1, 6)): b = 2*b           # e = 0 (a on b's path)
        elif mode < 0.7:                                             # a rival grown backwards from a's path
            b = random.choice(pa[:len(pa)//2])
            for _ in range(random.randint(1, 30)):
                opts = [2*b]
                if (2*b - c) % m == 0 and ((2*b - c)//m) % 2 == 1 and (2*b - c)//m > 0: opts.append((2*b - c)//m)
                b = random.choice(opts)
        else: b = random.choice(seeds)
        pb, ib = path(T, b, horizon)
        st['pairs'] += 1
        fp = first_pair(pa, pb, ib)
        if fp is None: continue
        e, s = fp
        # only use meetings well inside both nonrepeating segments
        if e + 50 >= len(pa) or s + 50 >= len(pb): continue
        st['meet'] += 1
        # simultaneity: s is also the least index of b's path that lies on a's path
        smin = min(j for j, y in enumerate(pb) if y in ia)
        assert smin == s and ia[pb[s]] == e
        # backtracking from any later common pair reaches (e, s)
        t = random.randint(0, 40); i, j = e + t, s + t
        assert pa[i] == pb[j]
        while i > 0 and j > 0 and pa[i-1] == pb[j-1]: i -= 1; j -= 1
        assert (i, j) == (e, s); st['backtrack_ok'] += 1
        # every "new meeting" (both indices >= 1, different penultimates) of b with a is (e, s) itself
        news = [(ii, jj) for jj, y in enumerate(pb) if y in ia for ii in [ia[y]] if ii >= 1 and jj >= 1 and pa[ii-1] != pb[jj-1]]
        assert news == ([(e, s)] if e >= 1 and s >= 1 else []); st['unique_new_ok'] += 1
        if a == b: st['timezero_ab'] += 1
        # padding: least k with p = 2^k a > C (m b + c)
        k = 0
        while (2**k)*a <= C*(m*b + c): k += 1
        p = (2**k)*a
        if e == 0:
            st['e0'] += 1; continue          # F >= 0 = e, nothing to show
        pp, ip = path(T, p, k + e + 60)
        if s >= 1:
            st['both'] += 1
            E = k + e
            assert pp[E] == pb[s] and pp[E-1] != pb[s-1]            # b is a new rival of p at date k+e
            ratio = mult(T, m, b, s) / mult(T, m, p, E)
            assert ratio > 1; st['ratio_ok'] += 1; st['fork_ok'] += 1
        else:
            st['s0'] += 1
            v = (b & -b).bit_length() - 1; u = b >> v
            y = m*u + c                                               # the even alternate predecessor of T(u)
            E = k + e + v + 1
            assert y % 2 == 0 and pp[E-1] == u and T(y) == pp[E] and y != u and y <= m*b + c
            assert y not in ip                                        # y is not on p's path (it would repeat T(u))
            ratio = mult(T, m, y, 1) / mult(T, m, p, E)
            assert ratio > 1; st['ratio_ok'] += 1; st['fork_ok'] += 1
    stats[name] = st

seedsC = list(range(10**6, 10**6 + 4000))
check('3x+1', 3, 1, seedsC, 5000, 3000)
check('3x-1 mirror', 3, -1, seedsC, 5000, 3000)
# 5x+1: keep seeds that have not repeated within 3000 steps (apparently escaping)
T5 = mk(5, 1)
esc = [x for x in range(3, 4000, 2) if len(path(T5, x, 3000)[0]) == 3000][:300]
check('5x+1', 5, 1, esc + [2*x for x in esc], 3000, 3000)
for k, v in stats.items(): print(k, v)

# Promise handling of the 1 -> 2 test when only a is promised: a positive answer is always an exhibited
# common state, so it can never be false; a wrong (garbage) bound on b's side can only hide a real
# intersection if b escapes, which is the promised case. Demonstration on 5x+1 with cycling b.
cyc = [x for x in range(1, 200) if len(path(T5, x, 3000)[0]) < 3000]
fp_count = 0
for a in esc[:100]:
    pa, ia = path(T5, a, 3000)
    for b in cyc[:30]:
        pb, ib = path(T5, b, 3000)
        garbage = random.randint(0, 100)
        if set(pa[:3000]) & set(pb[:garbage + 1]): fp_count += 1
print("5x+1: apparently-escaping a vs cycling b, intersections found with arbitrary b-side bounds:", fp_count)
print("all assertions passed")
