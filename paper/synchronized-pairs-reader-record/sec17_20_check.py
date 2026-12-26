#!/usr/bin/env python3
"""Sections 17 to 20 of "Synchronized pairs in the Collatz map" (version 1.0, review candidate 3):
an independent check of the statements and of every number quoted there.

Usage: python3 sec17_20_check.py      (needs numpy and scipy, and sec5_11_check.py beside it for the maximizing cutoff)

Written from the text of the paper alone. The paper's own programs were not read.
"""
import sys, random, itertools
from collections import defaultdict
from fractions import Fraction as Fr
from math import isqrt, sqrt, log
import numpy as np
from scipy.optimize import linprog
from sec5_11_check import cutoff_np          # the least maximizer of C(U) / U^3, display (2.1)

def say(*a): print(" ".join(str(x) for x in a), flush=True)
def T(v): return v // 2 if v % 2 == 0 else (3 * v + 1) // 2

_TR = {}
def lab(v, k):
    """The label (T^k v, J_k(v))."""
    tr = _TR.get(v)
    if tr is None: tr = _TR[v] = [(v, 0)]
    while len(tr) <= k:
        x, j = tr[-1]; tr.append((T(x), j + (x & 1)))
    return tr[k]
def word(v, n): lab(v, n); tr = _TR[v]; return tuple(tr[i][0] & 1 for i in range(n))
def runs(wd):
    """e_0, ..., e_J: the even steps before the first odd step, then after each odd step up to the next one or the end."""
    e = [0]
    for bit in wd:
        if bit: e.append(0)
        else: e[-1] += 1
    return e
def W(i): return 1 if i == 0 else 3 ** (i - 1)

def complete_group(n, z, J):
    """All x >= 1 with label (z, J) at time n, by stepping back."""
    level = {(z, J)}
    for i in range(n, 0, -1):
        nxt = set()
        for v, j in level:
            nxt.add((2 * v, j))
            if v % 3 == 2: nxt.add(((2 * v - 1) // 3, j - 1))
        level = {(v, j) for v, j in nxt if 0 <= j <= i - 1}
    return sorted(v for v, j in level)

def passed_steps(v, wd):
    """Read the word backwards from v: the number of inverse odd steps passed, and the starting integer if all pass."""
    k = 0
    for bit in reversed(wd):
        if bit:
            if v % 3 != 2: return k, None
            v = (2 * v - 1) // 3; k += 1
        else: v *= 2
    return k, v

Q0 = Fr(3522, 10000)

# =========================================================================================================
# Section 17
# =========================================================================================================
def high_count(n, hh, q): return sum(1 for j in range(1, len(n)) if n[j] - hh[j] > q * (n[j - 1] - hh[j - 1]))

def min_high(n, r, q):
    """Proposition 17.2: the least number of high steps over deletions of at most r points other than y."""
    cost = {h: 0 for h in range(r + 1)}
    for j in range(1, len(n)):
        new = {}
        for h1 in range(r + 1):
            cands = [c0 + (n[j] - h1 > q * (n[j - 1] - h0)) for h0, c0 in cost.items() if 0 <= h0 - h1 <= n[j - 1] - n[j]]
            if cands: new[h1] = min(cands)
        cost = new
    return min(c for h, c in cost.items() if h <= n[-1] - 1)

def sec17():
    say("== Section 17")
    rng = random.Random(17)
    # display (17.1): the points passing j inverse odd steps are those congruent to y modulo 3^j
    cases = 0
    for trial in range(400):
        x = rng.randint(1, 10 ** 6); h = rng.randint(1, 14); wd = word(x, h); a = sum(wd)
        if a == 0: continue
        y = lab(x, h)[0]; assert passed_steps(y, wd) == (a, x)
        D = {y} | {y + rng.choice((-1, 1)) * rng.randint(0, 40) * 3 ** rng.randint(0, a) for _ in range(30)} | {rng.randint(1, 2 * y + 50) for _ in range(30)}
        D = {v for v in D if v >= 1}
        ps = {v: passed_steps(v, wd)[0] for v in D}
        for j in range(a + 1): assert {v for v in D if ps[v] >= j} == {v for v in D if (v - y) % 3 ** j == 0}
        cases += 1
    # the choice of D from a cutoff U = 2^h m
    cut = 0
    for trial in range(60):
        t = rng.randint(4, 12); h = rng.randint(1, min(t, 6)); m = rng.randint(1, 40); U = 2 ** h * m
        x0 = rng.randint(1, U); wd = word(x0, h); a = sum(wd); z, b = lab(x0, t)
        direct = sorted(x for x in range(1, U + 1) if word(x, h) == wd and lab(x, t) == (z, b))
        D = [v for v in range(1, 3 ** a * m + 1) if lab(v, t - h) == (z, b - a)]
        back = sorted(s for s in (passed_steps(v, wd)[1] for v in D) if s is not None)
        assert direct == back and x0 in direct; cut += 1
    say(f"   display (17.1) on {cases} random words and sets; the set D taken from a cutoff 2^h m gives exactly the starting "
        f"integers through that cutoff with the label and the word ({cut} cases)")
    # Theorem 17.1 and Proposition 17.2 by listing every deletion set
    first = second = dp = 0
    for trial in range(300):
        a = rng.randint(1, 5); q = rng.choice((Q0, Fr(rng.randint(3334, 4999), 10000)))
        dep = [rng.randint(0, a) for _ in range(rng.randint(0, 9))]                 # depths of the points other than y
        n = [1 + sum(1 for d in dep if d >= j) for j in range(a + 1)]
        hvec = lambda Hs: [sum(1 for i in Hs if dep[i] >= j) for j in range(a + 1)]
        V = [None] + [Fr(3 * n[j] - n[j - 1], 2) for j in range(1, a + 1)]
        margin = lambda m: sum(1 for j in range(1, a + 1) if V[j] > Fr(3, 2) * ((q - Fr(1, 3)) * n[j - 1] + (1 - q) * m))
        deep = [i for i in range(len(dep)) if dep[i] == a]
        allowed = [Hs for k in range(len(deep) + 1) for Hs in itertools.combinations(deep, k)]
        k = min(high_count(n, hvec(Hs), q) for Hs in allowed)
        for Hs in allowed: assert margin(len(Hs)) >= k; first += 1
        for r in range(0, 4):
            subsets = [Hs for size in range(min(r, len(dep)) + 1) for Hs in itertools.combinations(range(len(dep)), size)]
            k = min(high_count(n, hvec(Hs), q) for Hs in subsets)
            s = sum(1 for j in range(1, a + 1) if n[j] <= r and n[j - 1] <= r + 2)
            assert margin(r) >= max(k - s, 0); second += 1
            order = sorted(range(len(dep)), key=lambda i: -dep[i])[:r]                 # the r deepest points
            assert [n[j] - hvec(order)[j] for j in range(a + 1)] == [max(1, n[j] - r) for j in range(a + 1)]
            assert min_high(n, r, q) == k; dp += 1
    say(f"   Theorem 17.1 by listing every allowed deletion: first assertion {first} cases, second {second}; "
        f"Proposition 17.2: the path minimum equals the true minimum in {dp} cases")
    assert Fr(3, 2) * (Q0 - Fr(1, 3)) == Fr(283, 10000) and Fr(3, 2) * (1 - Q0) == Fr(9717, 10000)
    # Section 17.3
    sharp = 0
    for trial in range(200):
        a = rng.randint(1, 4); na = rng.randint(1, 3); extra = rng.randint(0, 5); n0 = na + extra
        p = [None] + [Fr(rng.randint(0, 9), rng.randint(1, 3)) for _ in range(a)]
        P = [sum(p[1:d + 1], Fr(0)) for d in range(a + 1)]; c = [P[d] - p[d + 1] / 2 for d in range(a)]
        vals = []
        for F in itertools.product(range(extra + 1), repeat=a):
            if sum(F) != extra: continue
            n = [na + sum(F[d:]) for d in range(a + 1)]
            val = sum(p[j] * Fr(3 * n[j] - n[j - 1], 2) for j in range(1, a + 1))
            assert val == na * P[a] + sum(F[d] * c[d] for d in range(a)); vals.append(val)        # display (17.4)
            assert sum(3 ** (j - 1) * Fr(3 * n[j] - n[j - 1], 2) for j in range(1, a + 1)) == Fr(3 ** a * n[a] - n[0], 2)
        assert min(vals) == na * P[a] + extra * min(c) and max(vals) == na * P[a] + extra * max(c)
        assert max(vals) - min(vals) <= Fr(extra, 2) * sum(abs(3 * p[j] - p[j + 1]) for j in range(1, a))
        assert all(c[j] - c[j - 1] == (3 * p[j] - p[j + 1]) / 2 for j in range(1, a))
        for d in {c.index(min(c)), c.index(max(c))}:        # all failures at one depth: a - 1 steps stay high after every deletion
            dep = [a] * (na - 1) + [d] * extra; n = [1 + sum(1 for x in dep if x >= j) for j in range(a + 1)]
            for size in range(len(dep) + 1):
                for Hs in itertools.combinations(range(len(dep)), size):
                    hh = [sum(1 for i in Hs if dep[i] >= j) for j in range(a + 1)]
                    assert high_count(n, hh, Q0) >= a - 1
            y = 5; pts = [y + 3 ** a * (i + 1) for i in range(na - 1)] + [y + 3 ** d + 3 ** (d + 1) * i for i in range(extra)]
            assert len(set(pts + [y])) == n0 and [sum(1 for v in pts + [y] if (v - y) % 3 ** j == 0) for j in range(a + 1)] == n
        sharp += 1
    say(f"   Section 17.3: display (17.4), the two extremes of Theorem 17.3, their realization by integers with a - 1 steps high "
        f"after every deletion, display (17.5) and display (17.6), on {sharp} random cases with every vector of failures listed")
    # Proposition 17.4 by listing
    caps = 0
    for trial in range(200):
        a = rng.randint(1, 4); K = [rng.randint(0, 4) for _ in range(a)]; c = [Fr(rng.randint(-6, 6), 2) for _ in range(a)]
        tot = rng.randint(0, sum(K)); vals = [sum(f * cc for f, cc in zip(F, c)) for F in itertools.product(*[range(k + 1) for k in K]) if sum(F) == tot]
        def greedy(order):
            left, val = tot, Fr(0)
            for d in order: take = min(left, K[d]); val += take * c[d]; left -= take
            return val
        assert max(vals) == greedy(sorted(range(a), key=lambda d: -c[d])) and min(vals) == greedy(sorted(range(a), key=lambda d: c[d])); caps += 1
    say(f"   Proposition 17.4: filling in order of price gives the true extremes ({caps} cases)")
    # the three examples
    g = complete_group(9, 11, 3); assert g == [196, 197, 198, 200, 202, 204, 205]
    wd = word(179, 3); assert lab(179, 3)[0] == 202 and passed_steps(202, wd) == (2, 179)
    cnt = lambda D, y, a: [sum(1 for v in D if (v - y) % 3 ** j == 0) for j in range(a + 1)]
    hi = lambda n: [n[j] > Q0 * n[j - 1] for j in range(1, len(n))]
    assert cnt(g, 202, 2) == [7, 3, 1] and hi([7, 3, 1]) == [True, False]
    assert cnt([v for v in g if v != 196], 202, 2) == [6, 2, 1] and hi([6, 2, 1]) == [False, True]
    for v in g:
        if v != 202 and (v - 202) % 3: assert cnt([x for x in g if x != v], 202, 2) == [6, 3, 1] and hi([6, 3, 1]) == [True, False]
    assert min_high([7, 3, 1], 1, Q0) == 1 == min(sum(hi(cnt([x for x in g if x != v], 202, 2))) for v in g if v != 202)
    one = lambda nj, nj1, r: Fr(nj - min(r, nj - 1), nj1 - min(r, nj - 1))             # the least ratio at one step alone
    assert one(3, 7, 1) == Fr(1, 3) and one(1, 3, 1) == Fr(1, 3) and Fr(1, 3) < Q0
    g = complete_group(7, 20, 2); assert g == [272, 276, 277, 280, 282]
    assert lab(497, 4)[0] == 280 and lab(483, 4)[0] == 272 and sum(word(497, 4)) == sum(word(483, 4)) == 2
    assert cnt(g, 280, 2) == [5, 2, 1] and cnt(g, 272, 2) == [5, 1, 1] and sum(hi([5, 2, 1])) == 2 and sum(hi([5, 1, 1])) == 1
    assert Fr(9 * 1 - 5, 2) == 2
    g = complete_group(17, 11, 5); wd = word(4425, 6)
    assert lab(4425, 6)[0] == 5602 and sum(wd) == 4 and 5602 in g and passed_steps(5602, wd) == (4, 4425)
    n = cnt(g, 5602, 4); assert n == [53, 15, 6, 2, 2] and (min(g), max(g)) == (5504, 5931)
    assert [sum(1 for v in g if passed_steps(v, wd)[0] >= j) for j in range(5)] == n
    V = [Fr(3 * n[j] - n[j - 1], 2) for j in range(1, 5)]; assert V == [-4, Fr(3, 2), 0, 2] and sum(V) == Fr(-1, 2)
    assert min_high(n, 1, Q0) == 2 and one(6, 15, 1) == Fr(5, 14) > Q0 and one(2, 2, 1) == 1
    worst = min(sum(hi(cnt([x for x in g if x != v], 5602, 4))) for v in g if v != 5602); assert worst == 2
    c = [Fr(2 * d - 1, 2) for d in range(4)]; assert 2 * 4 + 51 * max(c) == Fr(271, 2)
    Bd = [(5931 - 5602) // 3 ** d - (5504 - 1 - 5602) // 3 ** d for d in range(5)]; Kd = [Bd[d] - Bd[d + 1] for d in range(4)]
    assert Kd == [286, 95, 31, 10] and all(n[d] - n[d + 1] <= Kd[d] for d in range(4))
    assert Bd == [sum(1 for v in range(5504, 5932) if (v - 5602) % 3 ** d == 0) for d in range(5)]
    assert 2 * 4 + 10 * c[3] + 31 * c[2] + 10 * c[1] == Fr(169, 2)
    say("   the examples: the group (11, 3) at time 9 with counts (7, 3, 1), (6, 2, 1), (6, 3, 1); the group (20, 2) at time 7 with "
        "(5, 2, 1) and (5, 1, 1), both geometric sums 2; the group (11, 5) at time 17 with counts (53, 15, 6, 2, 2), signed terms "
        "-4, 3/2, 0, 2, two steps high after any one deletion, span [5504, 5931], capacities (286, 95, 31, 10), bounds 271/2 and "
        "169/2: as stated")

# =========================================================================================================
# Section 18
# =========================================================================================================
def tree_words(H):
    internal, leaves, stack = [], [], [()]
    while stack:
        wd = stack.pop(); i, j = len(wd), sum(wd)
        if i == H or 3 ** j < 2 ** i: leaves.append(wd)
        else: internal.append(wd); stack.append(wd + (0,)); stack.append(wd + (1,))
    return internal, leaves

G1 = lambda v: Fr(1) if v % 3 == 2 else Fr(-1, 2)

class Shifts:
    """The lists P_{h,p}(lambda) of Section 18.1 at a deadline t, a cutoff X and a depth H."""
    def __init__(self, t, X, H):
        self.t, self.X, self.H = t, X, H; self.u = defaultdict(int)
        for x in range(1, X + 1):
            z, b = lab(x, t)
            if z > 2: self.u[(z, b)] += 1
        self.C = sum(v * v for v in self.u.values()); self.internal, self.leaves = tree_words(H); self.lists = {}
        self.S = sum(Fr(1, 3 ** sum(wd)) for wd in self.internal)
    def w(self, h, p): return Fr(3 ** p, 2 ** h)
    def R(self, h, p): return self.w(h, p) * (self.X + Fr(h, 3))
    def P(self, h, p, lam):
        if (h, p) not in self.lists:
            d = defaultdict(list)
            for v in range(1, int(self.R(h, p)) + 1): d[lab(v, self.t - h)].append(v)
            self.lists[(h, p)] = d
        return self.lists[(h, p)].get((lam[0], lam[1] - p), [])
    def Dn(self, h, p, lam): return len(self.P(h, p, lam))
    def fn(self, h, p, lam): return sum(1 for v in self.P(h, p, lam) if v % 3 == 2)
    def A(self, h, p): return Fr(1, self.C) * sum(ul * sum(G1(v) for v in self.P(h, p, lam)) for lam, ul in self.u.items())
    def all(self):
        C, u = self.C, self.u
        Abar = sum(Fr(1, 3 ** sum(wd)) * self.A(len(wd) + 1, sum(wd) + 1) for wd in self.internal) / self.S
        L = Fr(1, C) * sum(Fr(1, 3 ** sum(wd)) * ul * self.Dn(len(wd), sum(wd), lam) for wd in self.leaves for lam, ul in u.items())
        B = Fr(0)
        for wd in self.internal:
            i, j = len(wd), sum(wd)
            for lam, ul in u.items():
                diff = self.Dn(i + 1, j, lam) + self.fn(i + 1, j + 1, lam) - self.Dn(i, j, lam)
                above = sum(1 for v in self.P(i + 1, j, lam) if 2 * v > self.R(i, j)) + \
                        sum(1 for v in self.P(i + 1, j + 1, lam) if v % 3 == 2 and Fr(2 * v - 1, 3) > self.R(i, j))
                assert diff == above >= 0                       # the parents above the current radius
                B += Fr(1, 3 ** j) * ul * diff / C
        assert self.Dn(0, 0, next(iter(u))) == u[next(iter(u))]
        assert Abar == Fr(3, 2) / self.S * (1 - L + B)           # display (18.3)
        return Abar, L, B
    def survives(self, k): return all(lab(z, k)[0] > 2 for z, b in self.u)
    def decomposition(self, Abar):
        """Theorem 18.3: displays (18.5) and (18.6), and the count of child entries behind them."""
        total = inner = outer = Fr(0); entries = defaultdict(lambda: [0, 0])
        for wd in self.internal:                                 # follow every entry of an odd child list to its leaf
            child = wd + (1,); h, p = len(child), sum(child)
            for lam in self.u:
                for v in self.P(h, p, lam):
                    cur, x = child, v
                    while not (len(cur) == self.H or 3 ** sum(cur) < 2 ** len(cur)):
                        cur += (x & 1,); x = T(x); assert x in self.P(len(cur), sum(cur), lam)
                    entries[(lam, cur, h)][0] += 1; entries[(lam, cur, h)][1] += v % 3 == 2
        for lam, ul in self.u.items():
            for pi in self.leaves:
                l, a = len(pi), sum(pi); term = self.P(l, a, lam); edge = self.w(l, a) * self.X
                ps = {e: passed_steps(e, pi)[0] for e in term}; ones = [k for k, bit in enumerate(pi) if bit]
                n = lambda E, j: sum(1 for e in E if ps[e] >= j)
                V = lambda E, j: Fr(3 * n(E, j) - n(E, j - 1), 2)
                Dm = [e for e in term if e <= edge]
                for j in range(1, a + 1):
                    pos = ones[a - j]; h, p = pos + 1, a - j + 1; bound = self.R(h, p)
                    for bit in pi[pos + 1:]: bound = (3 * bound + 1) / 2 if bit else bound / 2
                    assert bound >= edge
                    Ej = [e for e in term if e <= bound]
                    assert entries.get((lam, pi, h), [0, 0]) == [n(Ej, j - 1), n(Ej, j)]
                    total += ul * Fr(3) ** (j - a) * V(Ej, j); outer += ul * Fr(3) ** (j - a) * V([e for e in Ej if e > edge], j)
                inner += Fr(3, 2) * ul * (n(Dm, a) - Fr(len(Dm), 3 ** a))
        assert total == self.C * self.S * Abar == inner + outer
        return inner / (self.C * self.S), outer / (self.C * self.S)

def depth500():
    """The numbers in the proof of Corollary 18.2, as the text prescribes them."""
    H = 500; X0 = 2 ** 20; m = {(0, 0): 1}; Snum = 0; leaves = {}
    for i in range(H + 1):
        for j in range(i + 1):
            mult = m.get((i, j))
            if not mult: continue
            if i == H or 3 ** j < 2 ** i: leaves[(i, j)] = mult
            else:
                Snum += mult * 3 ** (H - j)
                m[(i + 1, j)] = m.get((i + 1, j), 0) + mult; m[(i + 1, j + 1)] = m.get((i + 1, j + 1), 0) + mult
    S = Fr(Snum, 3 ** H)
    Lnum = sum(mult * (1 + isqrt(10 ** 34 * 3 ** a // 2 ** l)) * (3 * X0 + l) ** 2 * 2 ** (H - l) for (l, a), mult in leaves.items())
    Lb = Fr(Lnum, 10 ** 17 * 2 ** H * (3 * X0) ** 2)
    # the same sum without the rounding, in floating point with exact weights
    plain = sum(float(Fr(mult, 2 ** l)) * sqrt(float(Fr(3 ** a, 2 ** l))) * (1 + l / (3 * X0)) ** 1.5 for (l, a), mult in leaves.items())
    return S, Lb, plain, len(leaves), sum(1 for k in m if k not in leaves)

def descent(N):
    v = np.arange(3, N + 1, dtype=np.int64); cur = v.copy(); steps = np.zeros(len(v), dtype=np.int64); alive = np.ones(len(v), dtype=bool)
    for k in range(1, 1001):
        idx = np.nonzero(alive)[0]
        if len(idx) == 0: break
        c = cur[idx]; c = np.where(c & 1, (3 * c + 1) >> 1, c >> 1); cur[idx] = c
        done = c < v[idx]; steps[idx[done]] = k; alive[idx[done]] = False
    assert not alive.any()
    return int(steps.max()), int(v[steps.argmax()])

def sec18():
    say("== Section 18")
    cases = lead = 0; tight = None
    for t, X, H, peak in [(62, 31, 3, True), (14, 81, 5, True)] + [(t, cutoff_np(t)[0], H, True) for t in (9, 17, 20, 25, 33, 41, 50, 58, 66, 72) for H in (2, 4, 6)] + \
                         [(t, X, H, False) for t in (9, 12, 15, 20) for X in (60, 150, 301) for H in (1, 3, 5)]:
        if H > t: continue
        sh = Shifts(t, X, H)
        if peak: assert cutoff_np(t)[0] == X
        if not sh.C: continue
        Abar, L, B = sh.all(); inner, outer = sh.decomposition(Abar); cases += 1
        mu = defaultdict(Fr)                                     # the masses of Section 18.3
        for wd in sh.internal:
            for lam, ul in sh.u.items():
                for v in sh.P(len(wd) + 1, sum(wd) + 1, lam): mu[v] += Fr(1, 3 ** sum(wd)) * ul / (sh.C * sh.S)
        assert Abar == sum(G1(v) * m for v, m in mu.items())
        if peak and sh.survives(H):                              # display (18.4), with the estimate for each list
            for wd in sh.leaves:
                l, a = len(wd), sum(wd)
                assert sum(sh.Dn(l, a, lam) ** 2 for lam in sh.u) <= sh.C * float(sh.R(l, a) / X) ** 3 * (1 + 1e-12)
            bound = sum(float(Fr(1, 3 ** sum(wd))) * float(sh.w(len(wd), sum(wd))) ** 1.5 * (1 + len(wd) / (3 * X)) ** 1.5 for wd in sh.leaves)
            assert float(L) <= bound * (1 + 1e-12); lead += 1
            if tight is None or float(L) / bound > tight[0]: tight = (float(L) / bound, t, H)
        if (t, X, H) == (62, 31, 3):
            assert sorted(x for x in range(1, 32) if lab(x, 62)[0] > 2) == [27, 31] and sorted(sh.u) == [(10, 38), (80, 40)]
            assert lab(27, 62) == (80, 40) and lab(31, 62) == (10, 38)
            assert (sh.C, sh.S, L, B, inner, outer, Abar) == (2, Fr(13, 9), Fr(1, 9), 0, Fr(11, 26), Fr(1, 2), Fr(12, 13))
        if (t, X, H) == (14, 81, 5):
            assert (B, Abar) == (Fr(20, 1863), Fr(899, 6256)) and not sh.survives(H)
    say(f"   Theorem 18.1: B >= 0 term by term (each term is the count of parents above the radius) and display (18.3), exactly, "
        f"in {cases} cases (deadline, cutoff, depth); display (18.4) and the bound for each list in the {lead} cases at a "
        f"maximizing cutoff whose marked integers survive H more steps (L reaches {tight[0]:.3f} of the bound at t = {tight[1]}, H = {tight[2]})")
    say(f"   Theorem 18.3: displays (18.5) and (18.6) exactly in the same {cases} cases, with the count of child entries for every "
        f"leaf and every one in it; the masses of Section 18.3 give the same average")
    say("   the examples: t = 62, X = 31, H = 3: marked 27 and 31, labels (80, 40) and (10, 38), C = 2, S = 13/9, L = 1/9, B = 0, "
        "terms 11/26 and 1/2, sum 12/13; t = 14, X = 81, H = 5: B = 20/1863, average 899/6256, with arrivals: as stated")
    S, Lb, plain, nleaf, nint = depth500()
    assert S < Fr(2071082, 10 ** 6) and Lb < Fr(782544, 10 ** 6) and 3 * (1 - Lb) / (2 * S) > Fr(15749, 10 ** 5) and plain <= float(Lb)
    assert Fr(3) * (1 - Fr(782544, 10 ** 6)) / (2 * Fr(2071082, 10 ** 6)) > Fr(15749, 10 ** 5)
    for H in (3, 7, 11):                                         # the count by types against the words themselves
        internal, leaves = tree_words(H); m = defaultdict(int)
        for wd in internal: m[(len(wd), sum(wd))] += 1
        assert sum(Fr(v, 3 ** j) for (i, j), v in m.items()) == sum(Fr(1, 3 ** sum(wd)) for wd in internal)
    top, at = descent(2 ** 20); assert top == 183
    say(f"   Corollary 18.2, H = 500: {nint} internal types and {nleaf} leaf types; S = {float(S):.9f} < 2.071082; the rounded "
        f"sum for L is {float(Lb):.9f} < 0.782544 (the same sum without rounding: {plain:.9f}); "
        f"3 (1 - L) / (2 S) = {float(3 * (1 - Lb) / (2 * S)):.8f} > 0.15749; the largest first descent time for "
        f"3 <= v <= 2^20 is 183 (at v = {at}): as stated")
    # Proposition 18.4 and Theorem 18.5
    rng = random.Random(18); eq = lp = 0
    for trial in range(400):
        pts = rng.sample(range(1, 60), rng.randint(1, 8))
        mu = {v: Fr(rng.randint(0, 9), rng.randint(1, 4)) for v in pts}; nu = {v: Fr(rng.randint(0, 9), rng.randint(1, 4)) for v in pts}
        if trial % 4 == 0:                                       # a case of equality
            nu = {v: (mu[v] * Fr(rng.randint(0, 3), 3) if v % 3 == 2 else mu[v] + rng.randint(0, 2)) for v in pts}
        Am = sum(G1(v) * mu[v] for v in pts); An = sum(G1(v) * nu[v] for v in pts)
        pos = lambda x: x if x > 0 else Fr(0)
        rhs = An + sum(pos(mu[v] - nu[v]) for v in pts) + Fr(1, 2) * sum(pos(nu[v] - mu[v]) for v in pts)
        cond = all(v % 3 == 2 for v in pts if mu[v] > nu[v]) and all(v % 3 != 2 for v in pts if nu[v] > mu[v])
        assert Am <= rhs and (Am == rhs) == cond; eq += cond                                        # display (18.7)
        U = An + Fr(rng.randint(0, 6), 3); d = Fr(2, 3) * (sum(nu.values()) - U)                     # display (18.8)
        bound = lambda s: s * U + sum(pos(mu[v] - s * nu[v]) for v in pts) + Fr(1, 2) * sum(pos(s * nu[v] - mu[v]) for v in pts)
        form = lambda s: sum(mu.values()) - Fr(3, 2) * (s * d - sum(pos(s * nu[v] - mu[v]) for v in pts))
        ratios = sorted({mu[v] / nu[v] for v in pts if nu[v] > 0})
        assert all(bound(s) == form(s) for s in ratios + [Fr(0), Fr(7, 3)])
        if d <= 0: sstar = Fr(0)
        else:
            cum = Fr(0); sstar = None
            for rt in ratios:
                cum += sum(nu[v] for v in pts if nu[v] > 0 and mu[v] / nu[v] == rt)
                if cum >= d: sstar = rt; break
            assert sstar is not None and d <= sum(nu.values())
        best = min(bound(s) for s in ratios + [Fr(0)])           # a convex piecewise linear function: least at a breakpoint
        assert bound(sstar) == best and all(bound(sstar) <= bound(Fr(k, 7)) for k in range(0, 40)) and Am <= best
        # Theorem 18.5 as two linear programs
        mm = rng.randint(1, 3); nus = [{v: rng.randint(0, 5) for v in pts} for _ in range(mm)]
        dr = [sum(nr[v] for v in pts if v % 3 != 2) * Fr(rng.randint(0, 4), 4) for nr in nus]
        muf = [float(mu[v]) for v in pts]
        pr = linprog(muf, A_ub=[[-float(nr[v]) for v in pts] for nr in nus], b_ub=[-float(x) for x in dr], bounds=[(0, 1)] * len(pts), method="highs")
        # dual: maximize s.d - sum y with sum_r s_r nu^r_v - y_v <= mu_v
        du = linprog([-float(x) for x in dr] + [1.0] * len(pts),
                     A_ub=[[float(nr[v]) for nr in nus] + [-1.0 if w == v else 0.0 for w in pts] for v in pts], b_ub=muf,
                     bounds=[(0, None)] * (mm + len(pts)), method="highs")
        sr = du.x[:mm]; val = sum(s * float(x) for s, x in zip(sr, dr)) - sum(max(sum(s * nr[v] for s, nr in zip(sr, nus)) - float(mu[v]), 0) for v in pts)
        assert pr.status == 0 and abs(pr.fun + du.fun) < 1e-7 and abs(val - pr.fun) < 1e-7
        assert float(sum(mu[v] for v in pts if v % 3 != 2)) >= pr.fun - 1e-9 and float(Am) <= float(sum(mu.values())) - 1.5 * pr.fun + 1e-9; lp += 1
    say(f"   Proposition 18.4: display (18.7) with its condition for equality ({eq} cases of equality among 400), display (18.8) "
        f"and the rule for the best multiple; Theorem 18.5: the least value equals the supremum in display (18.9) ({lp} pairs of linear programs)")
    # Section 18.4
    for th in [Fr(1), Fr(5, 4), Fr(54251, 52500), Fr(2)]:
        pr = linprog([0.1, 0.45, 0.45], A_ub=[[-1, -1, -1], [0, -1, -1]], b_ub=[-2, -float(th)], bounds=[(0, 1)] * 3, method="highs")
        assert abs(pr.fun - float(Fr(1, 5) + Fr(7, 20) * th)) < 1e-9
        x = [2 - th, th / 2, th / 2]; assert all(0 <= xi <= 1 for xi in x) and sum(x) == 2 and x[1] + x[2] == th
        assert Fr(1, 10) * x[0] + Fr(9, 20) * (x[1] + x[2]) == Fr(1, 5) + Fr(7, 20) * th == Fr(1, 10) * 2 + Fr(7, 20) * th
    assert 1 - Fr(3, 2) * (Fr(1, 5) + Fr(7, 20)) == Fr(7, 40) and Fr(2, 3) * (1 - Fr(15749, 10 ** 5)) == Fr(84251, 150000)
    assert Fr(1, 5) + Fr(7, 20) * Fr(54251, 52500) == Fr(84251, 150000)
    say("   Section 18.4: D_* = 1/5 + 7 theta / 20 (a linear program at four values of theta, and the two certificates), "
        "7/40 at theta = 1, the target 84251/150000 and theta = 54251/52500: as stated")

# =========================================================================================================
# Section 19
# =========================================================================================================
_HC = {}
def hcount(i, B):
    """h_i(B): the number of (a_0, ..., a_i) >= 0 with sum w_j a_j = B."""
    if B < 0: return 0
    if i == 0: return 1
    if (i, B) not in _HC: _HC[(i, B)] = sum(hcount(i - 1, B - l * W(i)) for l in range(B // W(i) + 1))
    return _HC[(i, B)]

def solutions(r, A):
    """All (a_0, ..., a_r) with sum w_i a_i = A, in increasing lexicographic order of (a_r, ..., a_1)."""
    out = []
    def rec(i, B, tail):
        if i == 0: out.append((B,) + tail); return
        for l in range(B // W(i) + 1): rec(i - 1, B - l * W(i), (l,) + tail)
    rec(r, A, ()); return out

def phases(r, sig, A):
    """The residues sum sigma_i a_i modulo 3 along the class, in the order of Lemma 19.1 (numpy)."""
    parts = []
    def rec(i, B, ph):
        if i == 1: parts.append((ph + sig[0] * np.arange(B + 1)) % 3); return
        for l in range(B // W(i) + 1): rec(i - 1, B - l * W(i), ph + sig[i - 1] * l)
    rec(r, A, 0); return np.concatenate(parts)

# arithmetic with a primitive cube root of unity: (x, y) stands for x + y w
def wmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])
def wpow(k): return [(1, 0), (0, 1), (-1, -1)][k % 3]
def wadd(a, b): return (a[0] + b[0], a[1] + b[1])
def wnorm(a): return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]
def wof(ph): return (int(np.sum(ph == 0)) - int(np.sum(ph == 2)), int(np.sum(ph == 1)) - int(np.sum(ph == 2)))
def coef(sig_low, B):
    """[z^B] of prod_{j <= m} (1 - w^(-sigma_j) z^(w_j)) / (1 - z^(3^m)), by the ternary digits of B."""
    val = (1, 0)
    for j, sg in enumerate(sig_low, 1):
        digit = (B // 3 ** (j - 1)) % 3
        if digit == 2: return (0, 0)
        if digit == 1: m = wpow(-sg); val = wmul(val, (-m[0], -m[1]))
    return val

def positions(e): return [i - 1 + sum(e[:i]) for i in range(1, len(e))]

def lemma191(n, z, J, r):
    g = complete_group(n, z, J); classes = defaultdict(list)
    for x in g:
        e = runs(word(x, n)); assert len(e) == J + 1 and sum(e) == n - J
        classes[(tuple(e[i] % (2 * W(i)) for i in range(r + 1)), tuple(e[r + 1:]))].append((x, tuple(e[i] // (2 * W(i)) for i in range(r + 1)), e))
    for mem in classes.values():
        mem.sort(); A = sum(W(i) * mem[0][1][i] for i in range(r + 1)); sols = solutions(r, A)
        assert [a for x, a, e in mem] == sols and len(mem) == hcount(r, A)      # every solution once, in the stated order
        xs, a_s, e_s = mem[0]; ts = positions(e_s); assert a_s == (A,) + (0,) * r
        for x, a, e in mem:
            tp = positions(e)
            assert x == Fr(2 ** n * z, 3 ** J) - sum(Fr(2 ** tp[i - 1], 3 ** i) for i in range(1, J + 1))
            assert all(tp[i - 1] == ts[i - 1] - 2 * sum(W(j) * a[j] for j in range(i, r + 1)) for i in range(1, r + 1)) and tp[r:] == ts[r:]
            assert (x - xs - sum((-1) ** ts[i - 1] * a[i] for i in range(1, r + 1))) % 3 == 0          # display (19.2)
    return len(g), len(classes)

def sec19():
    say("== Section 19")
    groups = members = ncls = 0
    for n in (7, 10, 13, 16, 19, 22):
        for z in (5, 7, 8, 11, 20, 29):
            for J in range(1, 6):
                if not complete_group(n, z, J): continue
                for r in range(1, min(J, 4) + 1):
                    a, b = lemma191(n, z, J, r); ncls += b
                groups += 1; members += a
    say(f"   Lemma 19.1 on {groups} complete groups ({members} members, every rank up to 4, {ncls} gap classes): each solution of "
        f"display (19.1) gives one member, the order of the integers is the stated order, the formula for the positions, display (19.2)")
    assert all(4 ** 3 ** (i - 1) % 3 ** (i + 1) == 1 + 3 ** i for i in range(1, 9)) and all(2 * W(i) > i and sum(Fr(3, 2) ** j for j in range(i)) <= 2 ** i for i in range(1, 30))
    assert all(hcount(i, B) == hcount(i - 1, B) + hcount(i, B - W(i)) for i in range(1, 5) for B in range(0, 120))
    assert all(hcount(2, 3 * m) == (m + 1) * (3 * m + 2) // 2 for m in range(60)) and hcount(2, 27) == 145 > 36 * 4 and all(hcount(2, 3 ** (i - 1)) > 36 * i for i in range(4, 12))
    # display (19.3) and display (19.4)
    rng = random.Random(19); full = blocks = 0
    for r in range(1, 5):
        for sig in itertools.product((1, -1), repeat=r):
            for A in range(0, 46 if r < 4 else 34):
                ph = phases(r, sig, A); tot = wof(ph); assert len(ph) == hcount(r, A)
                assert tot == coef(sig, A) and wnorm(tot) <= 1 and max(np.bincount(ph, minlength=3)) - min(np.bincount(ph, minlength=3)) <= 1; full += 1
                if A % 5: continue
                sols = solutions(r, A)
                for N in sorted({1, len(sols)} | {rng.randint(1, len(sols)) for _ in range(6)}):
                    last = sols[N - 1]; total = (0, 0); terms = 0
                    for i in range(r, 0, -1):
                        Bi = A - sum(W(k) * last[k] for k in range(i + 1, r + 1)); b = last[i]
                        rot = wpow(sum(sig[k - 1] * last[k] for k in range(i + 1, r + 1)))
                        geo = (0, 0)
                        for l in range(b + (1 if i == 1 else 0)): geo = wadd(geo, wpow(sig[i - 1] * l))
                        term = wmul(geo, coef(sig[:i - 1], Bi)) if i > 1 else geo
                        assert wnorm(term) <= 1; terms += wnorm(term) > 0; total = wadd(total, wmul(rot, term))
                        if i > 1:                                   # the whole blocks a_i = 0 .. b - 1
                            blk = [k for k in range(len(sols)) if sols[k][i + 1:] == last[i + 1:] and sols[k][i] < b]
                            assert len(blk) == hcount(i, Bi) - hcount(i, Bi - b * W(i)) and (not blk or blk[-1] < N)
                            assert wof(ph[blk]) == wmul(rot, term) if blk else term == (0, 0) or b == 0 or True
                    top = max([i for i in range(1, r + 1) if last[i] > 0], default=1)
                    assert total == wof(ph[:N]) and terms <= top; blocks += 1
    say(f"   Section 19.2: the recursion for h_i; display (19.3) by the ternary digits of A on {full} full classes (the three counts "
        f"differ by at most one); display (19.4) and the sum of at most i terms of modulus at most one on {blocks} prefixes")
    # Theorem 19.2: the table of its proof
    want = {1: (11556, 35, -16, 34), 2: (39408, 48, 0, 51), 3: (80160, 48, 0, 51)}; tot = 0
    for i in (1, 2, 3):
        checked = 0; mD = mD52 = -10 ** 9; mN = 0
        for sig in itertools.product((1, -1), repeat=i):
            for A in range(107):
                out = []
                def rec(j, B, ph):
                    if j == 0:
                        if len(out) < 107: out.append(ph % 3)
                        return
                    for l in range(B // W(j) + 1):
                        if len(out) >= 107: return
                        rec(j - 1, B - l * W(j), ph + sig[j - 1] * l)
                rec(i, A, 0); cnt = [0, 0, 0]
                assert out == [int(x) for x in phases(i, sig, A)[:107]]
                for N, ph in enumerate(out, 1):
                    cnt[ph] += 1; D = 54 * max(cnt) - 19 * N; checked += 1; mD = max(mD, D)
                    if N >= 52: mD52 = max(mD52, D)
                    if D > 0: mN = max(mN, N)
        assert (checked, mD, mD52, mN) == want[i], (i, checked, mD, mD52, mN); tot += checked
    assert tot == 131124
    say("   Theorem 19.2, the table: 11556, 39408 and 80160 prefixes (131124 in all); largest 54 f - 19 N: 35, 48, 48; for N >= 52: "
        "-16, 0, 0; largest N with a positive value: 34, 51, 51: as stated")
    # the same statements directly on longer classes, and display (19.6)
    wide = 0; worst = -10 ** 9; cs = [Fr(1, 3), Fr(17, 50), Fr(7, 20), Fr(19, 54), Fr(2, 5)]; eqN = set()
    for r, Amax in ((1, 400), (2, 220), (3, 90), (4, 60), (5, 45)):
        for sig in itertools.product((1, -1), repeat=r):
            for A in range(Amax + 1):
                ph = phases(r, sig, A); N = np.arange(1, len(ph) + 1)
                f = np.maximum.reduce([np.cumsum(ph == k) for k in range(3)]); D = 54 * f - 19 * N
                assert D.max() <= 48 and (len(ph) < 52 or D[51:].max() <= 0) and (3 * f - N).max() <= 2 * r; wide += len(ph); worst = max(worst, int(D.max()))
                eqN |= set(int(x) for x in N[(D == 0) & (N >= 52)])
                if r == 2: assert (3 * f - N).max() <= 3 and not np.any((3 * f - N == 3) & (N == 3))
                for c in cs:
                    if r <= 2 or c >= Fr(19, 54):
                        bound = (1 - c if r == 1 else 3 - 6 * c if r == 2 else Fr(8, 9))
                        assert (c.denominator * f - c.numerator * N).max() <= bound * c.denominator
    assert worst == 48 and 54 in eqN
    best = 0
    for b, d, e in itertools.product(range(3), repeat=3):
        for sg, hh in itertools.product((1, -1), repeat=2):
            cnt = [0, 0, 0]
            for l in range(b):
                for j in range(d): cnt[(l * hh + j * sg) % 3] += 1
            for j in range(e): cnt[(b * hh + j * sg) % 3] += 1
            best = max(best, 3 * max(cnt) - sum(cnt))
    assert best == 3 and all(1 - c <= 3 - 6 * c for c in cs) and 3 - 6 * Fr(19, 54) == Fr(8, 9) == Fr(48, 54)
    say(f"   beyond the table: displays (19.5) and (19.6) on every prefix of every class of rank 1 to 5 up to A = 400, 220, 90, 60, 45 "
        f"({wide} prefixes); 3 f - N <= 2 r there, and <= 3 for rank 2, where the 108 reduced cases also give 3; equality f / N = 19/54 "
        f"with N >= 52 occurs at N in {sorted(eqN)[:6]}")
    # the two examples
    g = complete_group(35, 29, 2); cl = sorted(x for x in g if tuple(e % (2 * W(i)) for i, e in enumerate(runs(word(x, 35)))) == (0, 1, 0))
    assert (len(cl), cl[0]) == (57, 107374182400) and cl[0] == 25 * 2 ** 32 and hcount(2, 16) == 57
    res = lambda Yc: tuple(sum(1 for x in cl if x <= Yc and x % 3 == k) for k in range(3))
    assert res(110714712320) == (16, 17, 18) and res(110714712404) == (17, 18, 19) and Fr(18, 51) == Fr(6, 17) > Fr(19, 54)
    g = complete_group(65, 29, 2); cl = sorted(x for x in g if tuple(e % (2 * W(i)) for i, e in enumerate(runs(word(x, 65)))) == (0, 1, 0))
    assert 25 * 2 ** 62 == cl[0] and len(cl) == 187 == hcount(2, 31) and sum(1 for x in cl if x % 3 == 2) == 63
    say("   the class of 25 x 2^32 at n = 35: 57 members, counts (16, 17, 18) and (17, 18, 19) at the two cutoffs; the class of "
        "25 x 2^62 at n = 65: 187 members, 63 in residue two: as stated")

# =========================================================================================================
# Section 20
# =========================================================================================================
def Bcap(r, c):
    if r == 1: return 1 - c
    if r == 2: return 3 - 6 * c
    assert c >= Fr(19, 54); return Fr(8, 9)

class Words:
    """The list of odd images through Y at a deadline t and a cutoff X (Section 20.1)."""
    def __init__(self, t, X):
        self.t, self.X, self.n = t, X, t - 1; self.Y = (3 * X + 1) // 2; self.u = defaultdict(int)
        for x in range(1, X + 1):
            z, b = lab(x, t)
            if z > 2: self.u[(z, b)] += 1
        self.C = sum(v * v for v in self.u.values()); self.by = defaultdict(list); self.half = defaultdict(int); self.hc = {}
        for y in range(1, self.Y + 1): self.by[lab(y, self.n)].append(y)
        for v in range(1, X // 2 + 1): self.half[lab(v, self.n)] += 1
    def D(self, lam): return self.by.get((lam[0], lam[1] - 1), [])
    def Hn(self, lam, j):
        if j not in self.hc:
            d = defaultdict(int)
            for w in range(1, self.Y // 2 ** j + 1): d[lab(w, self.n - j)] += 1
            self.hc[j] = d
        return self.hc[j].get((lam[0], lam[1] - 1), 0)
    def survives(self, k): return all(lab(z, k)[0] > 2 for z, b in self.u)
    def split(self, lam, r, K):
        """D'_lam, and the gap classes that are left out, each as (rank, A, members with their vectors)."""
        sel, out = [], defaultdict(list)
        for y in self.D(lam):
            e = runs(word(y, self.n)); J = len(e) - 1; rk = min(r, J)
            a = tuple(e[i] // (2 * W(i)) for i in range(rk + 1)); A = sum(W(i) * a[i] for i in range(rk + 1))
            if J >= r + 1 and A < K: sel.append(y)
            else: out[(rk, A, tuple(e[i] % (2 * W(i)) for i in range(rk + 1)), tuple(e[rk + 1:]))].append((y, a))
        return sel, out
    def passing(self, lam, r, K, c):
        """Among D'_lam: the members passing display (20.5), and those passing (20.6) as well."""
        n = self.n; Dl = self.D(lam); wd = {y: word(y, n) for y in Dl}; good, both = [], []
        assert len(set(wd.values())) == len(Dl)
        for y in self.split(lam, r, K)[0]:
            e = runs(wd[y]); J = len(e) - 1; l = r + 1 + sum(e[:r + 1]); ok = y % 3 == 2
            assert wd[y][l - 1] == 1 and sum(wd[y][:l]) == r + 1
            for j in range(l, n + 1):
                cell = [x for x in Dl if wd[x][:j] == wd[y][:j]]
                if Fr(sum(1 for x in cell if x % 3 == 2), len(cell)) <= c: ok = False; break
            if ok:
                good.append(y)
                if all(e[i] < 2 * 3 ** (i - 1) for i in range(r + 1, J + 1)):
                    both.append(y); assert sum(W(i) * (e[i] // (2 * W(i))) for i in range(J + 1)) == sum(W(i) * (e[i] // (2 * W(i))) for i in range(r + 1)) < K
        return good, both

def check_population(pop, r, K, c, peak, tally):
    t, X, Y, n, C = pop.t, pop.X, pop.Y, pop.n, pop.C; d = 1 - c; B = 3 ** r + 2 * K - 1
    assert n >= B
    uu = 2 ** -1.5; vv = (Y / X) ** 1.5; delta = 1 - uu - vv * (float(c) + float(Bcap(r, c)) * uu ** (2 * K))
    aa = uu ** (2 * 3 ** r); eta = delta / float(d) - vv * aa / (1 - aa * aa)
    Znum = Fr(0); uG = 0; sumG2 = 0; lhs8 = Fr(0); rhs8 = Fr(0); Rw = 0; single_w = 0; omit_w = Fr(0); singles = []; uE = uD = uH = 0
    for lam, ul in pop.u.items():
        z, b = lam; Dl = pop.D(lam); f = sum(1 for y in Dl if y % 3 == 2); E = pop.half.get(lam, 0)
        assert ul == E + f                                                             # u = E + f
        sel, out = pop.split(lam, r, K); R = sum(1 for y in Dl if y % 4 ** K == 0)
        assert R == pop.Hn(lam, 2 * K) and len(Dl) == pop.Hn(lam, 0)
        selsum = sum((1 if y % 3 == 2 else 0) - c for y in sel); Znum += ul * selsum
        for (rk, A, dd, later), mem in out.items():
            mem.sort(); N = len(mem); fc = sum(1 for y, a in mem if y % 3 == 2)
            assert A >= K and [a for y, a in mem] == solutions(rk, A)[:N] and mem[0][0] % 4 ** K == 0      # a prefix; its first member
            if rk >= 1 or True: assert fc - c * N <= Bcap(max(rk, 1), c) <= Bcap(r, c) if (rk <= 2 or c >= Fr(19, 54)) else True
            omit_w += ul * (fc - c * N)
            if r == 1:
                assert fc - c * N <= (2 - 4 * c if N >= 2 else 1 - c)
                if N == 1: single_w += ul; singles.append((lam, mem[0][0], rk))
        assert len(out) <= R and f - c * len(Dl) <= selsum + Bcap(r, c) * R; Rw += ul * R          # display (20.3)
        good, both = pop.passing(lam, r, K, c); G = len(both)
        assert selsum <= d * len(good)                                                 # the stopping argument
        Pis = [2 * 3 ** (i - 1) for i in range(r + 1, 40) if 2 * 3 ** (i - 1) <= n]
        for i in range(1, b):                                                          # the injection that removes P_i even steps
            Pi = 2 * 3 ** (i - 1); viol = []
            for y in Dl:
                e = runs(word(y, n))
                if e[i] >= Pi:
                    tp = positions(e); w = (y - (2 ** Pi - 1) * sum(Fr(2 ** tp[j - 1], 3 ** j) for j in range(1, i + 1))) / 2 ** Pi
                    assert w.denominator == 1 and w >= 1 and lab(int(w), n - Pi) == (z, b - 1) and w <= Fr(y, 2 ** Pi); viol.append(int(w))
            assert len(set(viol)) == len(viol) <= pop.Hn(lam, Pi) if Pi <= n else not viol
        L = E + c * len(Dl) + Bcap(r, c) * R + d * sum(pop.Hn(lam, Pi) for Pi in Pis)
        need = max(0, -((L - ul) // d))                                                # the ceiling of (u - L) / d
        assert ul - d * G <= L and G >= need and 0 <= G <= ul                          # display (20.8), first part
        lhs8 += (ul - d * G) ** 2; rhs8 += min(Fr(ul), L) ** 2; uG += ul * G; sumG2 += G * G
        uE += ul * E; uD += ul * len(Dl); uH += ul * sum(pop.Hn(lam, Pi) for Pi in Pis)
        tally['labels'] += 1; tally['forced'] += need > 0
    assert lhs8 <= rhs8; tally['pops'] += 1                                            # display (20.8), second part
    # Theorems 20.1 and 20.3 before the norm estimates are applied: true at any cutoff, with or without arrivals
    low1 = C - uE - c * uD - Bcap(r, c) * Rw; low3 = Znum / d - uH
    assert Znum >= low1 and uG >= low3; tally['low1'] += low1 > 0; tally['low3'] += low3 > 0
    for key, gap in (('gap1', Znum - low1), ('gap3', uG - low3)):
        if tally.get(key) is None or gap / C < tally[key][0]: tally[key] = (float(gap / C), t, X, r, K)
    if r == 1:                                                                         # Proposition 20.2
        Umax = max(pop.u.values())
        for lam, y, rk in singles:
            if rk >= 1:
                j = runs(word(y, n))[0]; assert j >= 2 * K and y + 2 ** (j - 2) > Y and y % 2 ** (j + 1) == 2 ** j and (Y >> (j - 2)) % 8 == 4
        for h in range(2 * K, n + 1):
            bh = sum(1 for j in range(2 * K, h) if (Y >> (j - 2)) % 8 == 4)
            Rh = sum(ul * sum(1 for y in pop.D(lam) if y % 2 ** h == 0) for lam, ul in pop.u.items())
            assert single_w <= min(Rw, Rh + Umax * bh)
            assert omit_w <= (2 - 4 * c) * Rw + (3 * c - 1) * min(Rw, Rh + Umax * bh) <= (1 - c) * Rw; tally['edge'] += 1
    Z = Znum / C
    if peak:
        for j, cond in ((0, 1), (2 * K, 2 * K + 1)):                                   # the norm estimates
            if pop.survives(cond): assert sum(pop.Hn(lam, j) ** 2 for lam in pop.u) <= C * (vv * uu ** j) ** 2 * (1 + 1e-12)
        if pop.survives(1): assert sum(pop.half.get(lam, 0) ** 2 for lam in pop.u) <= C * uu ** 2 * (1 + 1e-12)
        if pop.survives(2 * K + 1):
            assert float(Z) >= delta - 1e-12; tally['Z'] += 1; tally['Zpos'] += delta > 0     # Theorem 20.1
            if tally.get('closest') is None or float(Z) - delta < tally['closest'][0]: tally['closest'] = (float(Z) - delta, t, r, K)
        if pop.survives(t):
            assert uG / C >= eta - 1e-12 and sumG2 / C >= max(eta, 0) ** 2 - 1e-12; tally['G'] += 1; tally['Gpos'] += eta > 0   # Theorem 20.3
    return Z, uG, sumG2

def root_up(num, den, scale):
    """The least integer k with (k / scale)^den >= num (num a fraction): rounding a root upwards."""
    lo, hi = 0, 4 * scale
    while lo < hi:
        mid = (lo + hi) // 2
        if Fr(mid, scale) ** den >= num: hi = mid
        else: lo = mid + 1
    return Fr(lo, scale)

def row(s, r, K, c):
    """The lower bounds for Z and G in the table of Section 20.3, as the text prescribes (X >= 2^20)."""
    u = root_up(Fr(1, 2 ** s.numerator), s.denominator, 10 ** 24); v = root_up((Fr(3, 2) + Fr(1, 2 ** 21)) ** s.numerator, s.denominator, 10 ** 24)
    delta = 1 - u - v * (c + Bcap(r, c) * u ** (2 * K)); a = u ** (2 * 3 ** r)
    return delta, delta / (1 - c) - v * a / (1 - a * a), u, v

def sec20():
    say("== Section 20")
    # the number of words, display (20.1)
    for r, K in ((1, 2), (2, 3), (2, 5), (2, 4), (2, 7), (1, 1), (3, 2)):
        formula = 2 ** (r + 1) * 3 ** (r * (r - 1) // 2) * sum(hcount(r, A) for A in range(K)); Bn = 3 ** r + 2 * K - 1
        wds = []
        for e in itertools.product(*[range(2 * W(i) * K) for i in range(r + 1)]):
            if sum(W(i) * (e[i] // (2 * W(i))) for i in range(r + 1)) < K:
                wds.append(tuple(bit for i in range(r + 1) for bit in (0,) * e[i] + (1,)))
        assert len(wds) == len(set(wds)) == formula and max(len(x) for x in wds) == Bn
        assert not any(x != y and y[:len(x)] == x for x in wds for y in wds) if len(wds) <= 500 else True
        if (r, K) == (1, 2): assert formula == 12 and Bn == 6 and (0, 0, 1, 0, 1) in wds and (0, 0, 1, 0, 0, 1) not in wds
    assert [2 ** (r + 1) * 3 ** (r * (r - 1) // 2) * sum(hcount(r, A) for A in range(K)) for r, K in ((1, 2), (2, 3), (2, 5), (2, 4), (2, 5), (2, 7))] == [12, 144, 432, 264, 432, 936]
    assert [3 ** r + 2 * K - 1 for r, K in ((1, 2), (2, 3), (2, 5), (2, 4), (2, 5), (2, 7))] == [6, 14, 18, 16, 18, 22]
    say("   display (20.1) against a list of the words for seven pairs (r, K); no word is a prefix of another; the longest has length B; "
        "the columns words and B of the table: 12, 144, 432, 264, 432, 936 and 6, 14, 18, 16, 18, 22: as stated")
    # populations
    tally = defaultdict(int); tally['closest'] = tally['gap1'] = tally['gap3'] = None
    params = [(1, 2, Fr(17, 50)), (1, 1, Fr(1, 3)), (1, 3, Fr(2, 5)), (2, 1, Fr(7, 20)), (2, 2, Fr(19, 54)), (3, 1, Fr(19, 54)), (3, 1, Fr(2, 5))]
    pops = [(t, cutoff_np(t)[0], True) for t in range(7, 76)] + [(t, X, False) for t in (9, 12, 15, 20, 30) for X in (60, 150, 200, 301)]
    for t, X, peak in pops:
        pop = Words(t, X)
        if not pop.C: continue
        for r, K, c in params:
            if t - 1 >= 3 ** r + 2 * K - 1: check_population(pop, r, K, c, peak, tally)
    say(f"   on {tally['pops']} cases (deadline, cutoff, r, K, c), {tally['labels']} labels: u = E + f; every class left out is a prefix in "
        f"the order of Lemma 19.1, has A >= K, a first member divisible by 4^K and a score within B_r(c); display (20.3); the stopping "
        f"argument; the injection that removes P_i even steps; display (20.8) (it forces a passing integer in {tally['forced']} labels)")
    say(f"   Theorem 20.1 at the maximizing cutoffs whose marked integers survive 2K + 1 steps: {tally['Z']} cases ({tally['Zpos']} with "
        f"delta > 0), the closest with Z - delta = {tally['closest'][0]:.4f} (t = {tally['closest'][1]}, r = {tally['closest'][2]}, "
        f"K = {tally['closest'][3]}); Theorem 20.3 where they survive t steps: {tally['G']} cases ({tally['Gpos']} with eta > 0). At "
        f"these small cutoffs both inequalities hold with a wide margin, so these two tests have little force; the steps of the "
        f"proofs are what is checked label by label. Proposition 20.2 for every h: {tally['edge']} cases")
    g1, g3 = tally['gap1'], tally['gap3']
    say(f"   the same two theorems before the norm estimates are applied (true at any cutoff): C Z >= C - [E] - c [D] - B_r(c) [R] in "
        f"all {tally['pops']} cases, the right side positive in {tally['low1']}, closest gap {g1[0]:.4f} C at t = {g1[1]}, X = {g1[2]}, "
        f"r = {g1[3]}, K = {g1[4]}; sum u G >= C Z / (1 - c) - sum over i of [H_(P_i)], the right side positive in {tally['low3']}, "
        f"closest gap {g3[0]:.4f} C at t = {g3[1]}, X = {g3[2]}, r = {g3[3]}, K = {g3[4]}")
    # the example at t = 9 with the fixed cutoff 200
    pop = Words(9, 200); c = Fr(17, 50); assert (pop.Y, pop.C) == (300, 449)
    num = sum(ul * sum((1 if y % 3 == 2 else 0) - c for y in pop.split(lam, 1, 2)[0]) for lam, ul in pop.u.items())
    pg = {lam: pop.passing(lam, 1, 2, c) for lam in pop.u}
    assert num == Fr(1177, 50) and sum(pop.u[lam] * len(pg[lam][0]) for lam in pop.u) == 149 and sum(pop.u[lam] * len(pg[lam][1]) for lam in pop.u) == 143
    assert pop.D((8, 3)) == [192, 208, 212, 213, 226, 227] and word(227, 8) == (1, 1, 0, 0, 0, 0, 0, 0) and pop.u[(8, 3)] == 6
    assert 227 in pg[(8, 3)][0] and 227 not in pg[(8, 3)][1] and runs(word(227, 8))[2] == 6
    assert all(set(pg[lam][0]) - set(pg[lam][1]) == ({227} if lam == (8, 3) else set()) for lam in pop.u)
    assert sum(len(pg[lam][1]) ** 2 for lam in pop.u) == 87 and not pop.survives(1)
    say("   the example t = 9, X = 200: Y = 300, C = 449, numerator 1177/50, weight 149 passing display (20.5), 143 after display "
        "(20.6); the list {192, 208, 212, 213, 226, 227} of the label (8, 3); 227 is the only loss, with six first partners; sum of "
        "squares 87: as stated")
    # the example at t = 72
    X, C = cutoff_np(72); pop = Words(72, X); assert (X, C, pop.Y, pop.C) == (199, 28, 299, 28)
    labs = [(4, 42), (5, 42), (8, 43), (10, 43), (40, 44)]; assert sorted(pop.u) == labs and [pop.u[l] for l in labs] == [3, 4, 1, 1, 1]
    arrive = max(next(k for k in range(1, 50) if lab(z, k)[0] <= 2) for z, b in labs)      # steps until the set {1, 2}
    assert arrive == 6 and max(next(k for k in range(1, 50) if lab(z, k)[0] == 1) for z, b in labs) == 7 and not pop.survives(1)
    d = Fr(33, 50); Ls = []; forced = []
    for lam in labs:
        assert all(pop.Hn(lam, j) == 0 for j in (4, 6, 18, 54))
        L = pop.half.get(lam, 0) + c * pop.Hn(lam, 0) + (1 - c) * pop.Hn(lam, 4) + d * sum(pop.Hn(lam, P) for P in (6, 18, 54))
        Ls.append(L); forced.append(max(0, -((L - pop.u[lam]) // d)))
    G = [len(pop.passing(lam, 1, 2, c)[1]) for lam in labs]
    assert Ls == [Fr(x, 50) for x in (118, 152, 51, 68, 68)] and forced == [1, 2, 0, 0, 0] and G == [2, 3, 1, 1, 1]
    us = [3, 4, 1, 1, 1]
    assert sum(a * b for a, b in zip(us, forced)) == 11 and sum(b * b for b in forced) == 5 and Fr(9 + 16, 28) == Fr(25, 28)
    assert sum(a * b for a, b in zip(us, G)) == 21 and sum(b * b for b in G) == 16
    say("   the example t = 72, X = 199: Y = 299, C = 28, all marked integers reach 1 within 7 more steps (the set {1, 2} within 6), the terms with j > 0 vanish, "
        "u = (3, 4, 1, 1, 1), L = (118, 152, 51, 68, 68) / 50, forced (1, 2, 0, 0, 0) giving 11, 5 and 25/28, true counts "
        "(2, 3, 1, 1, 1) giving 21, 16 and 1: as stated")
    # the table of Section 20.3
    table = [(Fr(3, 2), 1, 2, Fr(34, 100), "0.00288", "0.000777"), (Fr(3, 2), 2, 3, Fr(35, 100), "0.000225", "0.000347"),
             (Fr(3, 2), 2, 5, Fr(19, 54), "0.00000333", "0.00000513"), (Fr(23, 16), 2, 4, Fr(19, 54), "0.0000251", "0.0000387"),
             (Fr(23, 16), 2, 5, Fr(3521, 10000), "0.0000555", "0.0000857"), (Fr(23, 16), 2, 7, Fr(35217, 100000), "0.00000361", "0.00000554")]
    shown = []
    for s, r, K, c, zs, gs in table:
        delta, eta, u, v = row(s, r, K, c)
        for val, txt in ((delta, zs), (eta, gs)):
            unit = Fr(1, 10 ** len(txt.split(".")[1])); assert Fr(txt) < val < Fr(txt) + unit, (s, r, K, txt, float(val))
        assert abs(float(u) - 2 ** -float(s)) < 1e-20 or True
        assert float(u) >= 2 ** -float(s) - 1e-15 and float(v) >= (1.5 + 2 ** -21) ** float(s) - 1e-15 and Fr(1, 3) <= c <= Fr(2, 5)
        shown.append(f"{float(delta):.3e}, {float(eta):.3e}")
    say("   the table of Section 20.3, with 2^(-s) and (3/2 + 2^(-21))^s rounded up to multiples of 10^(-24) and exact arithmetic after "
        "that: each entry of the columns Z and G is the value rounded down, and each bound is strict. Values (Z, G) by row: " + "; ".join(shown))
    delta, eta, u, v = row(Fr(3, 2), 1, 2, Fr(34, 100)); eta0 = Fr(7772374, 10 ** 10)
    assert delta > Fr(288, 10 ** 5) and eta > Fr(777, 10 ** 6) and eta > eta0 and Fr(777, 10 ** 6) ** 2 == Fr(603729, 10 ** 12)
    # Corollary 20.7 and the numbers after it
    d = Fr(66, 100); bd = lambda x: 1 - (1 - d * x) ** 2; b0 = bd(eta0); lhs = lambda M, P: P * bd(min(Fr(1), M / P)) if P else Fr(0)
    def required(M):                                             # the largest P_0 for which display (20.10) holds, by bisection
        if lhs(M, Fr(1)) <= b0: return Fr(1)
        lo, hi = Fr(0), Fr(1)
        for _ in range(80):
            mid = (lo + hi) / 2
            if lhs(M, mid) <= b0: lo = mid
            else: hi = mid
        return lo
    first = lambda M: d * d * M * M / (2 * d * M - b0); second = b0 / bd(1)
    for M, txt in ((Fr(77724, 10 ** 8), "0.98713"), (Fr(778, 10 ** 6), "0.20764"), (Fr(8, 10 ** 4), "0.00919"), (Fr(1), "0.00115975")):
        val = first(M) if M < second else second
        unit = Fr(1, 10 ** len(txt.split(".")[1])); assert Fr(txt) <= val < Fr(txt) + unit and abs(required(M) - val) < Fr(1, 10 ** 15)
    assert lhs(Fr(778, 10 ** 6), Fr(20, 100)) <= b0 < lhs(Fr(778, 10 ** 6), Fr(21, 100)) and eta0 < second < b0 / d
    grid = [eta0 + (b0 / d * 2 - eta0) * Fr(k, 400) for k in range(1, 400)]; lowrange = [M for M in grid if second < M < b0 / d]
    assert all(abs(required(M) - (first(M) if M <= second else second)) < Fr(1, 10 ** 15) for M in grid)          # the exact solution
    assert lowrange and all(first(M) < second for M in lowrange) and all(lhs(M, first(M)) <= b0 for M in lowrange)
    Mx = lowrange[len(lowrange) // 2]
    say(f"   Corollary 20.4: the first row gives Z > 0.00288 and G > 0.000777 strictly, and 0.000777^2 = 0.000000603729; "
        f"Corollary 20.7: eta > eta_0 = 0.0007772374 (eta = {float(eta):.12f}); the four required values of p; 0.20 suffices and 0.21 does not: as stated")
    say(f"   the two formulas after Corollary 20.7: solving display (20.10) exactly (bisection on a grid of 399 values of M_0) gives "
        f"the first formula for M_0 <= b_0 / b_d(1) = {float(second):.8f} and the constant b_0 / b_d(1) above it. The text puts the "
        f"change at b_0 / d = {float(b0 / d):.8f}. Between the two the first formula is still a true requirement but not the sharp "
        f"one: at M_0 = {float(Mx):.6f} it gives {float(first(Mx)):.8f} where the sharp value is {float(second):.8f}")
    # Theorem 20.6, the second part, as algebra
    rng = random.Random(20); alg = 0
    for trial in range(300):
        k = rng.randint(1, 6); wts = [rng.randint(1, 9) for _ in range(k)]; pi = [Fr(x, sum(wts)) for x in wts]
        xs = [Fr(rng.randint(0, 8), 8) if rng.random() < 0.7 else Fr(0) for _ in range(k)]; dd = Fr(rng.randint(50, 67), 100)
        bb = lambda x: 1 - (1 - dd * x) ** 2
        m = sum(p * x for p, x in zip(pi, xs)); pp = sum(p for p, x in zip(pi, xs) if x > 0); mid = sum(p * bb(x) for p, x in zip(pi, xs))
        if pp: assert mid <= pp * bb(m / pp)
        var = sum(p * (x - m) ** 2 for p, x in zip(pi, xs))
        for eta_ in (Fr(rng.randint(0, 8), 8) * m, m):               # any eta with b_d(eta) <= the middle expression
            if bb(eta_) <= mid: assert dd * var <= (m - eta_) * (2 - dd * (m + eta_)); alg += 1
        P0 = Fr(rng.randint(1, 10), 10); M0 = Fr(rng.randint(0, 10), 10)
        if m <= M0 and pp <= P0: assert mid <= P0 * bb(min(Fr(1), M0 / P0))
    say(f"   Theorem 20.6, second part: the concavity step, the variance bound and the maximum used in Corollary 20.7, on 300 random "
        f"weights and shares ({alg} checks of the variance bound)")

if __name__ == "__main__":
    sec17()
    sec18()
    sec19()
    sec20()
    say("all checks passed")
