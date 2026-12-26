# Independent check of Sections 5 to 11 of "Synchronized pairs in the Collatz map" (review candidate 3):
# the first-meeting lists, the one-step comparison, separation, individual witnesses, the two ways of counting
# mergers, repetitions on the paths into one larger integer, the stopping values, the sums over incoming paths,
# the cost of the first crossing, the two examples in a fixed interval, covers, and the counts in groups with a
# high favorable fraction. Everything is recomputed from the definitions, in exact rational arithmetic unless a
# logarithm, a square root or a real power is involved (those are in floating point, or in 60-digit decimals
# where a margin is small).
# Usage: python3 sec5_11_check.py [path to main.tex, to compare the values plotted in the figure of Section 6.3]
import sys, re, itertools, random
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import log, exp, e, sqrt
import numpy as np
from sec34_check import Population, T, Q, entropy

getcontext().prec = 60
CC = Fr(501, 500); TOL = 1e-9
RNG = random.Random(511)

def say(*a):
    print(*a); sys.stdout.flush()

# ---------------------------------------------------------------------------------------------------------
# constants of Section 7.1, to 60 digits
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()
PD = LN2 / LN3                                                     # p = log_3 2
SIGMA = -(PD * PD.ln() + (1 - PD) * (1 - PD).ln()) / LN2
C0 = 3 + 2 * (PD / (1 - PD)) ** (2 * PD) / (1 - Decimal(2) ** (-SIGMA))
KAPPA = (PD / (1 - PD)).ln() / LN3
p_, sigma_, c0_, kappa_ = float(PD), float(SIGMA), float(C0), float(KAPPA)

def cutoff_np(t):
    """the least maximizer X of C(U) / U^3 at deadline t, and C(X); nothing beyond X^3 / C can win"""
    U = 1 << 12
    while True:
        v = np.arange(U + 1, dtype=np.int64); v[0] = 1; j = np.zeros(U + 1, dtype=np.int64)
        for _ in range(t):
            odd = (v & 1) == 1
            v = np.where(odd, (3 * v + 1) >> 1, v >> 1); j += odd
        idx = np.flatnonzero(v[1:] > 2)
        key = v[1:][idx] * 256 + j[1:][idx]
        order = np.argsort(key, kind='stable'); ks = key[order]; m = len(ks)
        if m:
            start = np.r_[True, ks[1:] != ks[:-1]]
            first = np.maximum.accumulate(np.where(start, np.arange(m), 0))
            rank = np.empty(m, dtype=np.int64); rank[order] = np.arange(m) - first
            inc = np.zeros(U, dtype=np.int64); inc[idx] = 2 * rank + 1
            cum = np.cumsum(inc)
            ratio = cum / np.arange(1, U + 1, dtype=np.float64) ** 3
            best = None
            for i in np.flatnonzero(ratio >= ratio.max() * (1 - 1e-9)).tolist():
                c, x = int(cum[i]), i + 1
                if best is None or c * best[1] ** 3 > best[0] * x ** 3: best = (c, x)
            C, X = best
            if X ** 3 <= U * C: return X, C
        U *= 4

class Ctx:
    """the quantities of Section 2 for the population at a cutoff X and deadline t"""
    def __init__(self, t, X, Y=None, Z=None, peak=True):
        self.t, self.X, self.peak = t, X, peak and X is not None
        self.Y = (3 * X + 1) // 2 if Y is None else Y
        self.Z = 501 * self.Y // 500 if Z is None else Z
        self.pop = pop = Population(t, self.Y, self.Z)
        self.F = pop.f[t]
        self.mark = lambda v: pop.val[v][t] > 2
        self.lab = lambda v: pop.label(v, t)
        self.S = [v for v in sorted(pop.G) if self.mark(v)]
        def counts(top, cond=lambda v: True):
            d = defaultdict(int)
            for v in range(1, top + 1):
                if self.mark(v) and cond(v): d[self.lab(v)] += 1
            return d
        self.nZ, self.nY = counts(self.Z), counts(self.Y)
        self.g = counts(self.Y, lambda v: v % 3 == 2)
        self.CZ = sum(n * n for n in self.nZ.values()); self.CY = sum(n * n for n in self.nY.values())
        if X is not None:                                               # a fixed interval has no cutoff X
            self.nX, self.nH = counts(X), counts(X // 2)
            self.C = sum(n * n for n in self.nX.values()); self.N = sum(self.nX.values())
            self.CH = sum(n * n for n in self.nH.values())
            self.M = Fr(self.C, self.N)
            self.A = sum(n for (z, _), n in self.nX.items() if z == 4)
            self.small = 10 ** 6 * self.A ** 2 <= 289 * self.C          # A <= 0.017 sqrt C
            if peak: assert self.CH * X ** 3 <= self.C * (X // 2) ** 3 and self.CZ * X ** 3 <= self.C * self.Z ** 3
        self.r = {i: max(gi - Q * self.nZ[i], 0) / (1 - Q) for i, gi in self.g.items()}
        self.R = sum(x * x for x in self.r.values())
        F = self.F
        self.pairs = [(x, y) for x in self.S for y in self.S if self.lab(x) == self.lab(y) and F[x] * F[y] > 0]
        assert self.R == sum(F[x] * F[y] for x, y in self.pairs)
        for k in range(t + 1):                                          # the weight in any group at any time is within its quota
            for B in pop.groups[k].values(): assert sum(F[v] for v in B) <= pop.omega(B)
        self._h = {}
    def h(self, x, y):
        k = (min(x, y), max(x, y))
        if k not in self._h: self._h[k] = self.pop.first_meeting(x, y)
        return self._h[k]
    def term(self, y):
        """the label at the deadline of any positive integer"""
        if y <= self.Z: return self.lab(y)
        x, J = y, 0
        for _ in range(self.t): J += x & 1; x = T(x)
        return x, J

# ---------------------------------------------------------------------------------------------------------
# Section 5
def word(v, s):
    w = []
    for _ in range(s): w.append(v & 1); v = T(v)
    return tuple(w)

def Fword(w):
    ones = [i for i, bit in enumerate(w) if bit]; j = len(ones)
    return sum((1 << i) * 3 ** (j - 1 - nu) for nu, i in enumerate(ones))

def first_meet(a, b, smax):
    x, y, jx, jy = a, b, 0, 0
    for s in range(smax + 1):
        if x == y and jx == jy: return s
        jx += x & 1; jy += y & 1; x = T(x); y = T(y)
    return None

def codes(a, s, Y, last_bit_rule=True):
    """the list D_s(a) of display (5.2), from all words of length s with the same number of ones"""
    ws = word(a, s); j = sum(ws); Fs = Fword(ws); res = set(); p3 = 3 ** (j + 1)
    for ones in itertools.combinations(range(s), j):
        if last_bit_rule and ((s - 1) in ones) == bool(ws[-1]): continue
        num = Fs - sum((1 << i) * 3 ** (j - 1 - nu) for nu, i in enumerate(ones))
        if num > 0 and num % p3 == 0 and 3 * (num // p3) <= Y - a: res.add(num // p3)
    return res

def sec5():
    say("== Section 5")
    n = 0
    for v in range(1, 3001):
        x, j = v, 0
        for s in range(41):
            if s in (1, 2, 3, 7, 20, 40): assert 2 ** s * x == 3 ** j * v + Fword(word(v, s)); n += 1
            j += x & 1; x = T(x)
    assert word(12, 3) == (0, 0, 1) and word(13, 3) == (1, 0, 0)
    say(f"   display (5.1): 2^s T^s v = 3^j v + F(w_s(v)) in {n} cases (v up to 3000, s up to 40); the two example words")
    cases = lists = extra = 0
    for Y, As, smax in ((299, [a for a in range(200, 300) if a % 3 == 2], 14), (101, [a for a in range(2, 102) if a % 3 == 2], 12)):
        for a in As:
            seen = set()
            for s in range(1, smax + 1):
                D = codes(a, s, Y)
                direct = {d for d in range(1, (Y - a) // 3 + 1) if first_meet(a, a + 3 * d, s) == s}
                assert D == direct and not (D & seen)
                seen |= D; cases += 1; lists += len(D)
                if s <= 10:                                     # control: without the rule on the last bit
                    loose = codes(a, s, Y, last_bit_rule=False)
                    agree = {d for d in range(1, (Y - a) // 3 + 1) if first_meet(a, a + 3 * d, s) is not None}
                    assert loose == agree; extra += len(loose - D)
    say(f"   Proposition 5.1: the list from the words equals the list of first meetings in {cases} cases (a, s); "
        f"{lists} gaps in all; lists disjoint over s")
    say(f"   control: without the condition on the last bit the words give every agreement at time s, first or not "
        f"({extra} more gaps in the cases with s <= 10)")

def sec5_joint(cx):
    pop, F = cx.pop, cx.F
    E = [(x, y) for x, y in cx.pairs if x != y]
    if not E: return None
    RE = sum(F[x] * F[y] for x, y in E)
    mu = {(x, y): float(F[x] * F[y] / RE) for x, y in E}
    pa = defaultdict(float); pah = defaultdict(float); partners = defaultdict(set)
    for (x, y), m in mu.items():
        a, b = min(x, y), max(x, y); hh = cx.h(x, y)
        pa[a] += m; pah[(a, hh)] += m; partners[(a, hh)].add(b)
    K = sum(m * log(m * cx.N) for m in pa.values())
    L = sum(m * (-log(F[x]) - log(F[y])) for (x, y), m in mu.items())
    lhs = float(RE / cx.N) * exp(K + L)
    HDP = entropy(mu.values()) - entropy(pa.values())
    assert abs(log(lhs) - HDP) < TOL
    HhP = entropy(pah.values()) - entropy(pa.values())
    Elogm = sum(m * log(len(partners[(min(x, y), cx.h(x, y))])) for (x, y), m in mu.items())
    Sh = lambda a, hh: sum(1 / pop.val[a][i] for i in range(hh) if pop.val[a][i] & 1)
    ES = sum(m * Sh(min(x, y), cx.h(x, y)) for (x, y), m in mu.items())
    first, second = 2 * e * cx.Y / 9 * ES, 2 * exp(HhP + Elogm)
    assert lhs <= first * (1 + TOL) and lhs <= second * (1 + TOL)
    m0 = max(len(v) for v in partners.values()); times = defaultdict(set)
    for (a, hh) in partners: times[a].add(hh)
    assert max(len(v) for v in times.values()) >= lhs / (2 * m0) - TOL
    return lhs, first, second

def sec5_example(cx):
    pop, F = cx.pop, cx.F
    assert (cx.t, cx.X, cx.Y, cx.Z, cx.N, cx.C, cx.A) == (72, 199, 299, 299, 10, 28, 3)
    assert cx.S == [146, 194, 257, 290, 293, 299]
    assert pop.group(290, 72) == [290, 291, 292, 293, 294, 299] and pop.label(290, 72) == (8, 42)
    assert pop.omega(pop.group(290, 72)) == Fr(16, 11) == (3 - 6 * Q) / (1 - Q)
    assert [i for i, x in cx.r.items() if x > 0] == [(8, 42)]
    table = {290: [1, 1, Fr(16, 33), Fr(16, 33), Fr(5, 11), Fr(5, 11), Fr(5, 11)],
             293: [1, Fr(16, 33), Fr(16, 33), 0, 0, 0, 0], 299: [1] * 7}
    for v, row in table.items(): assert [pop.f[k][v] for k in (0, 3, 4, 5, 9, 15, 72)] == row
    change = {v: [k for k in range(1, 73) if pop.f[k][v] != pop.f[k - 1][v]] for v in table}
    assert change == {290: [4, 9], 293: [3, 5], 299: []}
    assert (pop.group(290, 5), pop.group(293, 5), pop.group(299, 5)) == ([290, 291], [292, 293, 294], [299])
    assert (pop.group(290, 9), pop.group(299, 9)) == ([290, 291, 292, 293, 294], [299])
    assert pop.group(290, 14) == [290, 291, 292, 293, 294] and pop.group(290, 15) == [290, 291, 292, 293, 294, 299]
    assert pop.omega(pop.group(293, 5)) == 0 and pop.omega(pop.group(290, 9)) == Fr(5, 11)
    assert cx.R == Fr(256, 121) and sum(F[v] ** 2 for v in cx.S) == Fr(146, 121) and 2 * F[290] * F[299] == Fr(10, 11)
    assert cx.h(290, 299) == 15 and pop.label(290, 15) == (182, 9) and 3 * 193 + 1 == 2 * 290
    E = [(290, 299), (299, 290)]; RE = Fr(10, 11)
    assert Fr(RE, cx.N) == Fr(1, 11)                                               # rho_E M
    K, L = log(cx.N), -log(F[290]) - log(F[299])
    assert abs(log(2) - (log(1 / 11) + K + L)) < 1e-12 and abs(K - log(10)) < 1e-12 and abs(L - log(11 / 5)) < 1e-12
    # the height bound: w(a) = floor(min(Y - a, A_s(a)) / 3) at s = 15
    assert int(min(Fr(cx.Y - 290), pop.A(290, 15)) // 3) == 3
    assert (Fword(word(290, 9)), Fword(word(293, 9)), Fword(word(290, 15)), Fword(word(299, 15))) == (574, 331, 255706, 78559)
    assert (574 - 331) == 3 ** 5 and (255706 - 78559) == 3 * 3 ** 10 and sum(word(290, 9)) == 4 and sum(word(290, 15)) == 9
    lists = {s: codes(290, s, 299) for s in range(1, 16)}
    assert {s: D for s, D in lists.items() if D} == {9: {1}, 15: {3}}
    assert [first_meet(290, 290 + 3 * d, 72) for d in (1, 2, 3)] == [9, None, 15]
    # (5.3): both sides of the second bound equal two
    assert abs(float(Fr(RE, cx.N)) * exp(K + L) - 2) < 1e-12
    assert not cx.small
    say("   Section 5.2 (t = 72): cutoff, counts, the six marked favorable integers, the group with label (8, 42), "
        "the table of weights with the times of every change, the three panels of the figure, R = 256/121, "
        "146/121, 10/11, the label (182, 9) at time 15, the four values of F, the two gaps from the words, "
        "log 2 = log(1/11) + log 10 + log(11/5): all as stated")

# ---------------------------------------------------------------------------------------------------------
# Section 6
def one_step(cx):
    pop, t, X, C = cx.pop, cx.t, cx.X, cx.C
    nxt = {v: T(pop.val[v][t]) for v in range(1, X + 1)}
    lab1 = lambda v: (nxt[v], pop.J[v][t] + (pop.val[v][t] & 1))
    cnt1 = defaultdict(lambda: defaultdict(int))
    for v in range(1, X + 1):
        if nxt[v] > 2: cnt1[lab1(v)][cx.lab(v)] += 1
    C1 = sum(sum(d.values()) ** 2 for d in cnt1.values())
    Bp = sum(sum(d.values()) ** 2 - sum(n * n for n in d.values()) for d in cnt1.values())
    D4 = sum(n * n for (z, _), n in cx.nX.items() if z == 4)
    assert C1 == C - D4 + Bp
    vec = defaultdict(int)
    for i, n in cx.nH.items(): vec[i] += n
    for (z, j), n in cx.g.items(): vec[(z, j + 1)] += n
    assert {i: sum(d.values()) for i, d in cnt1.items()} == dict(vec)             # the counts at t + 1 are e + S g, label by label
    ee, nn = cx.CH, cx.CZ
    inner = sum(n * cx.nZ.get((z, j - 1), 0) for (z, j), n in cx.nH.items())
    theta = inner / sqrt(ee * nn) if ee * nn else 0.0
    alpha = (X // 2 / X) ** 1.5; beta = float(Q) * float(CC * cx.Y / X) ** 1.5
    q = float(Q); R = float(cx.R)
    mid = sqrt(ee + q * q * nn + 2 * q * inner)
    assert sqrt(C1) <= mid + (1 - q) * sqrt(R) + TOL and D4 <= cx.A ** 2
    if cx.peak:
        assert mid * mid <= C * (alpha ** 2 + beta ** 2 + 2 * alpha * beta * theta) + TOL
        rhs = sqrt(1 + (Bp - D4) / C) - sqrt(alpha ** 2 + beta ** 2 + 2 * alpha * beta * theta)
        assert (1 - q) * sqrt(R / C) >= rhs - TOL
    used = cx.peak and cx.small and theta <= 0.9
    if used: assert cx.R * 10000 > 23 * C
    return dict(C1=C1, Bp=Bp, D4=D4, theta=theta, ee=ee, nn=nn, inner=inner, used=used)

def separation(cx):
    F, C, N, X, Z = cx.F, cx.C, cx.N, cx.X, cx.Z
    n = strict = 0
    for eta in (Fr(1, 10 ** 5), Fr(1, 100), Fr(1, 4), Fr(1)):
        for u in (Fr(0), Fr(1, 2), Fr(1), Fr(2), Fr(5), cx.M / 10 ** 4):
            Rd = sum(F[x] ** 2 for x in cx.S if F[x] ** 2 >= eta)
            Rs = sum(F[x] * F[y] for x, y in cx.pairs if F[x] * F[y] >= eta and abs(y - x) > 3 * u)
            fl = u.numerator // u.denominator
            assert Rd + Rs >= cx.R - eta * cx.CZ - 2 * N * fl; n += 1
            if cx.peak and cx.small:
                assert (Rd + Rs) / C > Fr(9, 10000) - eta * Fr(Z, X) ** 3 - 2 * fl / cx.M; strict += 1
    return n, strict

def witnesses(cx, every_time=True):
    pop, t, X, Z, C, N, A, F, S = cx.pop, cx.t, cx.X, cx.Z, cx.C, cx.N, cx.A, cx.F, cx.S
    even = sum(1 for v in range(2, X + 1, 2) if cx.mark(v) and T(pop.val[v][t]) > 2)
    assert len(S) == N - A - even and even <= cx.CH
    if cx.peak: assert 8 * cx.CH <= C
    Bd = sum(1 for x in S for y in S if x != y and cx.lab(x) == cx.lab(y) and cx.h(x, y) == t) if t else 0
    n = 0; ok_prev = {}
    for j in (range(t + 1) if every_time else (0, t // 2, t)):
        gS = defaultdict(int)
        for v in S: gS[pop.label(v, j)] += 1
        pairs_j = sum(g * (g - 1) for g in gS.values()); ej = Bd if j == t else 0
        assert pairs_j <= C - N + ej
        U = defaultdict(int); singles = 0; members = []
        for B in pop.groups[j].values():
            if cx.mark(B[0]):
                assert all(cx.mark(v) for v in B)
                fav = [v for v in B if v in pop.G]
                if len(fav) == 1:
                    singles += 1; U[len(B)] += 1
                    if len(B) <= 2: members.append(fav[0])
        Ustar = U[1] + U[2]
        assert singles >= len(S) - pairs_j and 9 * (singles - Ustar) <= cx.CZ
        assert 9 * Ustar >= 9 * (2 * N - A - cx.CH - C - ej) - cx.CZ                           # the count, at any cutoff
        if cx.peak: assert Fr(Ustar, C) >= 2 / cx.M - Fr(9, 8) - Fr(Z, X) ** 3 / 9 - Fr(A + ej, C)   # display (6.5)
        if every_time and j:                                   # the favorable member had the property at the time before
            assert all(v in ok_prev for v in members)
        ok_prev = set(members); n += 1
        if j == t:
            one = [i for i, gi in cx.g.items() if gi == 1]
            diag = sum(F[v] ** 2 for v in S if cx.lab(v) in set(one))
            assert diag == U[1] + Fr(16, 33) ** 2 * U[2]
            if cx.peak and A == 0 and Bd == 0 and cx.M <= Fr(6, 5): assert Fr(Ustar, C) > Fr(24, 1000) and diag > Fr(564, 100000) * C
    return n, Bd

def ledger(cx):
    pop, t, F = cx.pop, cx.t, cx.F
    gam = {}
    for k in range(1, t + 1):
        for lab, B in pop.groups[k].items():
            kids = {pop.label(v, k - 1) for v in B}
            den = sum(pop.omega(pop.groups[k - 1][kl]) for kl in kids)
            gam[(k, lab)] = pop.omega(B) / den if den else Fr(1)
    tot = Pp = Pm = Fr(0); mergers = 0
    for k in range(1, t + 1):
        for lab, B in pop.groups[k].items():
            if not cx.mark(B[0]): continue
            kids = sorted({pop.label(v, k - 1) for v in B})
            assert len(kids) <= 2
            if len(kids) < 2: continue
            mergers += 1
            D0, D1 = pop.groups[k - 1][kids[0]], pop.groups[k - 1][kids[1]]
            r0, r1 = sum(F[v] for v in D0), sum(F[v] for v in D1)
            tot += r0 * r1                                    # the pairs across the two earlier groups first meet here
            for D, rD in ((D0, r0), (D1, r1)):
                prod = Fr(1)
                for i in range(k, t + 1): prod *= gam[(i, pop.label(D[0], i))]
                assert rD == pop.omega(D) * prod
            u, w = pop.chi(D0), pop.chi(D1)
            if u > 0 and w > 0: Pp += 2 * u * w
            elif min(u, w) < 0 < max(u, w): Pm += max(u, w) ** 2 - max(u + w, 0) ** 2
    assert tot == sum(F[x] * F[y] for x, y in cx.pairs if x < y)
    assert cx.R == sum(F[v] ** 2 for v in cx.S) + 2 * tot                        # display (6.6)
    assert cx.R == len(cx.S) + Pp - Pm                                           # the identity with signed excesses
    return mergers

def sec6_numbers(tex):
    say("== Section 6")
    worst_sum = 0; worst_prod = 9
    for X in range(3, 200001):
        Y = (3 * X + 1) // 2
        al = (X // 2 / X) ** 1.5; be = float(Q) * (1.002 * Y / X) ** 1.5
        worst_sum = max(worst_sum, al + be); worst_prod = min(worst_prod, 2 * al * be)
    assert worst_sum < 0.980049 and worst_prod > 0.24
    first = sqrt(1 - 0.017 ** 2); second = sqrt(0.980049 ** 2 - 0.024)
    assert first > 0.99985 and second < 0.968 and (0.99985 - 0.968) / 0.66 > sqrt(0.0023)
    say(f"   Proposition 6.1, numbers: over 3 <= X <= 200000 the largest alpha + beta is {worst_sum:.7f} < 0.980049, "
        f"the least 2 alpha beta is {worst_prod:.5f} > 0.24; the square roots {first:.6f} > 0.99985 and "
        f"{second:.6f} < 0.968; (0.99985 - 0.968) / 0.66 = {(0.99985 - 0.968) / 0.66:.6f} > sqrt(0.0023) = {sqrt(0.0023):.6f}")
    assert Fr(167, 100) ** 3 < 5 and Fr(5, 3) * CC == Fr(167, 100)
    v = 2 * Fr(5, 6) - Fr(9, 8) - Fr(167, 100) ** 3 / 9
    assert v > Fr(24, 1000) and Fr(24, 1000) * Fr(16, 33) ** 2 > Fr(564, 100000) and 2 ** 17 > 10 ** 5 > 2 ** 16
    say(f"   Theorems 6.2 and 6.3, numbers: 1.67^3 < 5; 0.0009 - 0.00005 - 0.0002 = 0.00065; "
        f"2 / (6/5) - 9/8 - 1.67^3 / 9 = {float(v):.6f} > 0.024; 0.024 (16/33)^2 = {float(Fr(24, 1000) * Fr(16, 33) ** 2):.6f} > 0.00564")
    # the example at t = 14
    X, C = cutoff_np(14); cx = Ctx(14, X); d = one_step(cx)
    assert (X, C, cx.A, d['ee'], d['nn'], d['inner'], d['D4'], d['Bp'], d['C1']) == (81, 69, 6, 5, 143, 18, 26, 0, 43)
    assert Fr(d['inner'] ** 2, d['ee'] * d['nn']) == Fr(324, 715) and d['theta'] < 0.9 and not cx.small
    say("   Section 6.3 (t = 14): X = 81, |e|^2 = 5, |n|^2 = 143, <e, Sn> = 18, theta^2 = 324/715, next count "
        "69 - 26 + 0 = 43, A = 6: as stated")
    # the figure at t = 17
    X, C = cutoff_np(17); assert (X, C) == (67, 27)
    if tex:
        src = open(tex, encoding='utf-8').read()
        line = next(l for l in src.splitlines() if 'plot coordinates' in l and '(47,8.97717)' in l)
        pts = [(int(a), b) for a, b in re.findall(r'\((\d+),([0-9.]+)\)', line[line.index('plot coordinates'):])]
        cnt = {}; Cu = 0; val = {}
        for v in range(1, 131):
            x, j = v, 0
            for _ in range(17): j += x & 1; x = T(x)
            if x > 2: n = cnt.get((x, j), 0); Cu += 2 * n + 1; cnt[(x, j)] = n + 1
            val[v] = Cu
        assert [a for a, _ in pts] == list(range(111))
        assert all(f"{1e5 * val[a + 20] / (a + 20) ** 3:.5f}" == b for a, b in pts)
        say(f"   figure of Section 6.3 (t = 17): all {len(pts)} plotted values equal 10^5 C(U) / U^3 for U = 20 to 130; X = 67, C = 27")
    return cx

# ---------------------------------------------------------------------------------------------------------
# Section 7
def stopping_set(U, memo={}):
    """the set of Section 7.1 for integers up to U (a fraction), with the number of exceptional inputs at each scale"""
    U = Fr(U)
    if U in memo: return memo[U]
    top = U.numerator // U.denominator
    if U < 4: res = (set(range(1, top + 1)), [])
    else:
        n = top.bit_length() - 1; exc = set()
        for v in range(1, top + 1):
            x, J = v, 0
            for i in range(1, n + 1):
                J += x & 1; x = T(x)
                if 2 ** i >= 4 * 3 ** J:
                    assert x <= U / 4 + Fr(i, 3) <= U / 2
                    break
            else:
                assert J > p_ * (n - 2)
                exc.add(v)
        sub, sizes = stopping_set(U / 2)
        res = (exc | sub, [(U, len(exc))] + sizes)
    memo[U] = res
    return res

def Dsteps(U): n = (Fr(U).numerator // Fr(U).denominator).bit_length() - 1; return n * (n + 1) // 2

def sec7_constants():
    say("== Section 7")
    assert abs(SIGMA - Decimal('0.9499555')) < Decimal('1e-7')
    s = Decimal('0.95')
    bound = 24 * (1 + C0 * 2 ** SIGMA) * (1 - 2 ** (SIGMA - s)) ** -5
    # K_s in closed form: (1 + D(2^(j+1)))^2 is a quartic in j, written in the basis of binomial(j, m)
    Pj = lambda j: Fr(1 + (j + 1) * (j + 2) // 2) ** 2
    diff = [Pj(j) for j in range(5)]; delta = []
    for m in range(5):
        delta.append(diff[0]); diff = [b - a for a, b in zip(diff, diff[1:])]
    def K(s):
        y, x = Decimal(2) ** (-s), Decimal(2) ** (SIGMA - s)
        geo = lambda z: sum(Decimal(int(dm)) * z ** m / (1 - z) ** (m + 1) for m, dm in enumerate(delta))
        return geo(y) + C0 * 2 ** SIGMA * geo(x)
    direct = sum(Decimal(2) ** (-j) * (1 + C0 * 2 ** ((j + 1) * SIGMA)) * Decimal(int(Pj(j))) for j in range(4000))   # s = 1
    assert abs(direct / K(Decimal(1)) - 1) < Decimal('1e-20')
    Ks = K(s)
    assert Ks < bound and Decimal('1.935e25') < bound < Decimal('1.945e25')
    for j in range(200):
        assert 1 + (j + 1) * (j + 2) // 2 <= (j + 2) ** 2 and (j + 2) ** 4 <= (j + 4) * (j + 3) * (j + 2) * (j + 1)
    say(f"   p = {float(PD):.7f}, sigma = {SIGMA:.10f}, c_0 = {float(C0):.5f}, kappa = {float(KAPPA):.6f}")
    say(f"   K_s at s = 0.95: exact value of the series {float(Ks):.4e}; the stated upper bound {float(bound):.4e} (the text says about 1.94e25)")
    for xi, val in (('1.15', '0.8575'), ('1.185', '0.82425'), ('1.228', '0.7834')):
        assert 1 - s * (Decimal(xi) - 1) == Decimal(val)
    ex = [1 + s / SIGMA - s * Decimal(xi) for xi in ('1.15', '1.185', '1.228')]
    assert all(a > Decimal(b) and a - Decimal(b) < Decimal('1e-5') for a, b in zip(ex, ('0.90754', '0.87429', '0.83344')))
    say("   exponents of Section 7.5 (0.8575, 0.82425, 0.7834) and of Section 8.4 "
        f"({', '.join(f'{float(a):.7f}' for a in ex)} against 0.90754, 0.87429, 0.83344): as stated")
    # the stopping values
    rows = []
    for U in (4, 5, 7, 8, 100, 1000, 4096, 50000, 65536, Fr(100001, 3)):
        S, sizes = stopping_set(U); D = Dsteps(U); top = Fr(U).numerator // Fr(U).denominator
        assert len(S) <= c0_ * float(U) ** sigma_
        for Us, k in sizes: assert k <= 2 * (p_ / (1 - p_)) ** (2 * p_) * float(Us) ** sigma_
        worst = 0
        for v in range(1, top + 1):
            x, k = v, 0
            while x not in S: x = T(x); k += 1
            worst = max(worst, k)
        assert worst <= D
        rows.append(f"U = {float(U):g}: {len(S)} values against the bound {c0_ * float(U) ** sigma_:.0f}, at most {worst} steps against {D}")
    say("   stopping values of Section 7.1, built as in the text: " + "; ".join(rows))

def lemma71(step, cycles, top, H, name, count_stops=False):
    vals, Js = {}, {}
    for v in range(1, top + 1):
        vs, js = [v], [0]
        for _ in range(H): js.append(js[-1] + (vs[-1] & 1)); vs.append(step(vs[-1]))
        vals[v], Js[v] = vs, js
    cyc_of = {x: cyc for cyc in cycles for x in cyc}
    groups = defaultdict(list)
    for v in range(1, top + 1): groups[(vals[v][H], Js[v][H])].append(v)
    st = defaultdict(int)
    for (z, _), B in groups.items():
        if len(B) < 2: continue
        if z in cyc_of: pz = len(cyc_of[z])
        else:
            x = z; pz = None
            for _ in range(10 ** 5):
                x = step(x); assert x != z
                if x in cyc_of: break
            else: raise RuntimeError(f"orbit of {z} not resolved")
        L = 1 + H // pz if pz else 1
        zs, zj = [z], [0]
        for _ in range(H): zj.append(zj[-1] + (zs[-1] & 1)); zs.append(step(zs[-1]))
        st['groups'] += 1; st['periodic'] += pz is not None
        for b in ([B[-1]] + RNG.sample(B[1:-1], min(2, len(B) - 2)) if len(B) > 2 else [B[-1]]):
            partners = [a for a in B if a < b]
            if not partners: continue
            hm = {a: next(k for k in range(H + 1) if vals[a][k] == vals[b][k] and Js[a][k] == Js[b][k]) for a in partners}
            st['receivers'] += 1; st['partners'] += len(partners)
            for i in range(H):                                 # one time: kept values differ from the receiving value,
                seen = {}                                      # and from the kept values of partners with another meeting time
                for a in partners:
                    if i < hm[a]:
                        y = vals[a][i]; assert y != vals[b][i]
                        if y in seen: assert seen[y] == hm[a]; st['shared'] += 1
                        else: seen[y] = hm[a]
            first = {}                                         # different times: the two identities of the lemma
            occ = sorted([(i, vals[b][i], Js[b][i]) for i in range(H + 1)] +
                         [(i, vals[a][i], Js[a][i]) for a in partners for i in range(hm[a])])
            for i, y, j in occ:
                i0, j0 = first.setdefault(y, (i, j))
                if i > i0:
                    assert pz is not None and (i - i0) % pz == 0 and zs[i - i0] == z and j - j0 == zj[i - i0]
                    st['repeats'] += 1
                else: assert j == j0
            for _ in range(3):                                 # one representative for each meeting time
                reps = {}
                for a in RNG.sample(partners, len(partners)): reps.setdefault(hm[a], a)
                cnt = defaultdict(int)
                for i in range(H + 1): cnt[vals[b][i]] += 1
                for hh, a in reps.items():
                    for i in range(hh): cnt[vals[a][i]] += 1
                m = max(cnt.values()); assert m <= L
                st['most'] = max(st['most'], m); st['L'] = max(st['L'], L)
            if count_stops:                                    # the counting in the proof of Theorem 7.2, s = 0.95
                s = 0.95; byh = defaultdict(list)
                for a in partners: byh[hm[a]].append(a)
                rep = {hh: max(As, key=lambda a: sum(vals[a][i] ** -s for i in range(hh))) for hh, As in byh.items()}
                lhs = sum(vals[a][i] ** -s for hh, a in rep.items() for i in range(hh)); rhs = 0.0
                big = max([vals[a][i] for hh, a in rep.items() for i in range(hh)] + [1])
                for sh in range(big.bit_length()):
                    U = 2 ** (sh + 1)
                    if U > 2 ** 15: rhs = None; break
                    S, _ = stopping_set(U); D = Dsteps(U); stops = defaultdict(int); shell = 0
                    for hh, a in rep.items():
                        for i in range(hh):
                            y = vals[a][i]
                            if y > U: continue
                            shell += 2 ** sh <= y < U
                            x, k = y, i
                            while x not in S: x = T(x); k += 1
                            assert k - i <= D
                            if k <= H: assert vals[a][k] == x
                            stops[(k, x) if k <= H else (H, z)] += 1
                    assert len(stops) <= L * (1 + len(S)) and all(c <= (1 + D) ** 2 for c in stops.values())
                    assert shell <= L * (1 + c0_ * U ** sigma_) * (1 + D) ** 2
                    rhs += 2.0 ** (-sh * s) * L * (1 + c0_ * U ** sigma_) * (1 + D) ** 2; st['shells'] += 1
                if rhs is not None: assert lhs <= rhs; st['sums'] += 1
    say(f"   Lemma 7.1 on the map {name}, integers up to {top}, horizon {H}: {st['groups']} groups ({st['periodic']} ending on a cycle), "
        f"{st['receivers']} larger integers with {st['partners']} smaller partners; {st['repeats']} repeated values, all at times "
        f"a multiple of the period apart with the stated difference of odd counts; an integer occurs at most {st['most']} times "
        f"(largest L_b {st['L']}); control: partners with the same meeting time share a value at the same time "
        f"{st['shared']} times, so one representative for each meeting time is needed" + (f"; counting of Theorem 7.2 on {st['shells']} dyadic ranges, the sum bounded in {st['sums']} cases" if count_stops else ""))

def capacity(cx, s):
    """Section 7.3 and Theorem 7.3 with the weights f(a) f(b) on all increasing pairs"""
    pop, F = cx.pop, cx.F
    inc = defaultdict(lambda: defaultdict(list))
    for x, y in cx.pairs:
        if x < y: inc[y][cx.h(x, y)].append(x)
    n = 0
    for b, byh in inc.items():
        u = {hh: F[b] * sum(F[a] for a in As) for hh, As in byh.items()}
        d = {hh: max((b - a) // 3 for a in As) for hh, As in byh.items()}
        acc = Fr(0)
        for hh in sorted(d, key=d.get): acc += u[hh]; assert acc <= d[hh]
        Fb, ub = sum(u.values()), max(u.values())
        assert float(Fb) ** (1 + s) <= (1 + s) * float(ub) * sum(dd ** s for dd in d.values()) * (1 + TOL)
        for hh, As in byh.items():
            a = min(As); Sodd = sum(1 / pop.val[a][i] for i in range(hh) if pop.val[a][i] & 1)
            assert Sodd >= 3 * log(b / a) - TOL and 3 * log(b / a) >= 9 * d[hh] / b - TOL
            best = max(sum(pop.val[a_][i] ** -s for i in range(hh)) for a_ in As)
            assert d[hh] ** s <= (b / 9) ** s * best * (1 + TOL)
        n += 1
    return n

def joined(cx):
    """Section 10.1: the two bounds on disjoint families of increasing pairs (no factor 2), and display (10.1)"""
    pop, F = cx.pop, cx.F
    inc = [(x, y) for x, y in cx.pairs if x < y]
    if not inc: return 0
    full = defaultdict(set)
    for a, b in inc: full[(a, cx.h(a, b))].add(b)
    Sh = lambda a, hh: sum(1 / pop.val[a][i] for i in range(hh) if pop.val[a][i] & 1)
    def B1(E):
        if not E: return 0.0
        RE = sum(F[x] * F[y] for x, y in E)
        mu = {pr: float(F[pr[0]] * F[pr[1]] / RE) for pr in E}
        pa = defaultdict(float); pah = defaultdict(float)
        for (a, b), m in mu.items(): pa[a] += m; pah[(a, cx.h(a, b))] += m
        K = sum(m * log(m * cx.N) for m in pa.values())
        L = sum(m * (-log(F[a]) - log(F[b])) for (a, b), m in mu.items())
        HhP = entropy(pah.values()) - entropy(pa.values())
        Elogm = sum(m * log(len(full[(a, cx.h(a, b))])) for (a, b), m in mu.items())
        ES = sum(m * Sh(a, cx.h(a, b)) for (a, b), m in mu.items())
        assert abs(log(float(RE) / cx.N) + K + L - (entropy(mu.values()) - entropy(pa.values()))) < TOL
        return cx.N * exp(-K - L) * min(e * cx.Y / 9 * ES, exp(HhP + Elogm))
    def B2(E):
        byb = defaultdict(lambda: defaultdict(list)); tot = 0.0
        for a, b in E: byb[b][cx.h(a, b)].append(a)
        for b, byh in byb.items():
            ub = max(F[b] * sum(F[a] for a in As) for As in byh.values())
            tot += sqrt(2 * float(ub) * sum(max((b - a) // 3 for a in As) for As in byh.values()))
        return tot
    n = 0; diag = float(sum(F[v] ** 2 for v in cx.S))
    for split in (lambda a, b: True, lambda a, b: False, lambda a, b: a % 2 == 0,
                  lambda a, b: cx.h(a, b) <= cx.t // 2, lambda a, b: (b - a) % 2 == 0):
        E1 = [pr for pr in inc if split(*pr)]; E2 = [pr for pr in inc if not split(*pr)]
        b1, b2 = B1(E1), B2(E2)
        assert float(sum(F[a] * F[b] for a, b in E1)) <= b1 * (1 + TOL) + TOL
        assert float(sum(F[a] * F[b] for a, b in E2)) <= b2 * (1 + TOL) + TOL
        assert float(cx.R) <= diag + 2 * (b1 + b2) + TOL
        n += 1
    return n

# ---------------------------------------------------------------------------------------------------------
# Section 8
def erase(cx, n, Qth, steps=True):
    pop, t, X, Z, C = cx.pop, cx.t, cx.X, cx.Z, cx.C
    Qth = Fr(Qth)
    def crossing(v):
        x, J = v, 0
        for i in range(1, n + 1):
            J += x & 1; x = T(x)
            if Fr(2 ** i, 3 ** J) >= Qth: return i, J, x
        return None
    def enters(z):
        for _ in range(n):
            z = T(z)
            if z <= 2: return True
        return False
    En = sum(m * m for (z, _), m in cx.nZ.items() if enters(z))
    rem = defaultdict(int); byi = defaultdict(list)
    for v in range(1, Z + 1):
        if not cx.mark(v): continue
        fc = crossing(v)
        if fc:
            rem[cx.lab(v)] += 1
            if not enters(pop.val[v][t]): byi[fc[0]].append((v,) + fc)
    touched = sum(m * m - (m - rem[i]) ** 2 for i, m in cx.nZ.items())
    q = float(Qth)
    bound = En + 2 * C * (Z / X) ** 1.5 * sum((1 + i * q) * ((Z / q + i / 3) / X) ** 1.5 for i in range(1, n + 1))
    assert touched <= bound + TOL
    if steps:
        rest = 0
        for i, lst in byi.items():
            assert len({J for _, _, J, _ in lst}) == 1
            Ui = Fr(Z) / Qth + Fr(i, 3); per_y = defaultdict(int); m_i = defaultdict(int)
            for v, _, J, y in lst:
                Qi = Fr(2 ** i, 3 ** J)
                assert Qth <= Qi < 2 * Qth and y <= Ui and 0 <= Qi * y - v <= i * Qth / 3
                assert cx.term(y)[0] > 2
                per_y[y] += 1; m_i[cx.lab(v)] += 1
            assert max(per_y.values()) <= 1 + i * Qth
            nU = defaultdict(int)
            for y in range(1, Ui.numerator // Ui.denominator + 1):
                lab = cx.term(y)
                if lab[0] > 2: nU[lab] += 1
            nUi = sum(m * m for m in nU.values())
            assert sum(m * m for m in m_i.values()) <= (1 + i * Qth) ** 2 * nUi and nUi * X ** 3 <= C * Ui ** 3
            rest += 2 * sum(m * cx.nZ[lab] for lab, m in m_i.items())
        assert touched <= En + rest
    return touched, En, cx.CZ, bound

def erase_count(cx, n, Qth):
    """the counting part of Proposition 8.1 at any cutoff: every step but the use of display (2.2)"""
    pop, t, Z = cx.pop, cx.t, cx.Z; Qth = Fr(Qth)
    def crossing(v):
        x, J = v, 0
        for i in range(1, n + 1):
            J += x & 1; x = T(x)
            if Fr(2 ** i, 3 ** J) >= Qth: return i, J, x
    def enters(z):
        for _ in range(n):
            z = T(z)
            if z <= 2: return True
        return False
    En = sum(m * m for (z, _), m in cx.nZ.items() if enters(z))
    rem = defaultdict(int); byi = defaultdict(list)
    for v in range(1, Z + 1):
        if cx.mark(v):
            fc = crossing(v)
            if fc:
                rem[cx.lab(v)] += 1
                if not enters(pop.val[v][t]): byi[fc[0]].append((v,) + fc)
    touched = sum(m * m - (m - rem[i]) ** 2 for i, m in cx.nZ.items()); rest = 0
    for i, lst in byi.items():
        assert len({J for _, _, J, _ in lst}) == 1
        Ui = Fr(Z) / Qth + Fr(i, 3); per_y = defaultdict(int); m_i = defaultdict(int); nU = defaultdict(int)
        for v, _, J, y in lst:
            Qi = Fr(2 ** i, 3 ** J)
            assert Qth <= Qi < 2 * Qth and y <= Ui and 0 <= Qi * y - v <= i * Qth / 3 and cx.term(y)[0] > 2
            per_y[y] += 1; m_i[cx.lab(v)] += 1
        for y in range(1, Ui.numerator // Ui.denominator + 1):
            lab = cx.term(y)
            if lab[0] > 2: nU[lab] += 1
        assert max(per_y.values()) <= 1 + i * Qth
        assert sum(m * m for m in m_i.values()) <= (1 + i * Qth) ** 2 * sum(m * m for m in nU.values())
        rest += 2 * sum(m * cx.nZ[lab] for lab, m in m_i.items())
    assert touched <= En + rest
    return touched

def interval_bound(Y, Qth):
    n = (3 * Y - 1).bit_length(); ret = [0] * (Y + 1)
    for v in range(1, Y + 1):
        x, J, ok = v, 0, True
        for i in range(1, n + 1):
            J += x & 1; x = T(x)
            if 2 ** i >= Qth * 3 ** J: ok = False; break
        ret[v] = ok
    pref = [0] * (Y + 1)
    for v in range(1, Y + 1): pref[v] = pref[v - 1] + ret[v]
    B0 = 6 ** sigma_ * float(Qth) ** kappa_; worst = 0.0
    pw = [0.0] + [B0 * D ** sigma_ for D in range(1, Y + 1)]
    for b in range(2, Y + 1):
        for D in range(1, (b - 1) // 3 + 1):
            c = pref[b - 1] - pref[b - 3 * D - 1]
            if c > worst * pw[D]: worst = c / pw[D]
    assert worst <= 1
    return n, sum(ret), worst

# ---------------------------------------------------------------------------------------------------------
# Sections 9 and 10
def sec9_10():
    say("== Sections 9 and 10 (t = 32, Y = Z = 2017)")
    cx = Ctx(32, None, 2017, 2017); pop, F, t = cx.pop, cx.F, 32
    score = lambda v, k: 33 * pop.omega(pop.group(v, k))
    rows = {1931: (33, 33, 33, (47, 13), 30), 1934: (33, 33, 33, (47, 13), 30),
            1979: (33, 33, 33, (143, 14), 32), 2003: (33, 33, 16, (143, 14), 32)}
    for v, row in rows.items(): assert (score(v, 2), score(v, 3), score(v, 4), pop.label(v, 26), score(v, 26)) == row
    assert len({pop.label(v, 4) for v in rows}) == 4
    cross = [(x, y) for x in (1931, 1934) for y in (1979, 2003)]
    least = sum(min(score(x, k) for k in (2, 3, 4)) * min(score(y, k) for k in (2, 3, 4)) for x, y in cross)
    assert least == (33 + 33) * (33 + 16) and score(1931, 26) * score(1979, 26) == 30 * 32 and Fr(least, 960) == Fr(539, 160)
    assert all(cx.h(x, y) == 32 for x, y in cross) and pop.label(1931, 32) == (182, 18)
    assert 2017 < Fr(182 * 2 ** 32, 3 ** 18) < 2018
    say("   Section 9.1: the table of scores and labels, four distinct groups at time 4, least cost (33 + 33)(33 + 16), "
        "later product 30 * 32, ratio 539/160, first meeting at 32 with label (182, 18), 182 * 2^32 / 3^18 < 2018: as stated")
    b = 1814
    byh = defaultdict(list)
    for a in cx.S:
        if a < b and cx.lab(a) == cx.lab(b) and F[a] > 0: byh[cx.h(a, b)].append(a)
    assert dict(byh) == {16: [1802, 1805], 25: [1754, 1757, 1769], 28: [1721, 1727, 1739]}
    d = {hh: max((b - a) // 3 for a in As) for hh, As in byh.items()}; assert d == {16: 4, 25: 20, 28: 31}
    u = {hh: F[b] * sum(F[a] for a in As) for hh, As in byh.items()}
    Fb = sum(u.values()); assert Fb == Fr(641144, 609961)
    acc = tele = Fr(0); vh = {}
    for hh in sorted(d, key=d.get): acc += u[hh]; vh[hh] = acc; tele += u[hh] * (2 * acc - u[hh])
    assert tele == Fb ** 2
    V = lambda k, dd: pop.f[k][b] * sum(pop.f[k][b - 3 * j] for j in range(1, dd + 1))
    refined = {}
    for k in (0, 8, 16, 24, 32):
        assert all(vh[hh] <= V(k, d[hh]) for hh in d)
        refined[k] = sum(u[hh] * (2 * V(k, d[hh]) - u[hh]) for hh in d)
    first = 2 * max(u.values()) * sum(d.values())
    got = [f"{float(Fb ** 2):.3f}", f"{float(first):.3f}"] + [f"{float(refined[k]):.3f}" for k in (0, 8, 16, 24, 32)]
    assert got == ['1.105', '74.329', '52.372', '11.126', '6.676', '5.268', '2.597'], got
    nonpartners = [b - 3 * j for j in range(1, 32) if F[b - 3 * j] > 0 and b - 3 * j not in sum(byh.values(), [])]
    say(f"   Section 9.2 (b = 1814): the three lists of partners, d_h = 4, 20, 31, F_b = 641144/609961, F_b^2 = {got[0]}, "
        f"first bound {got[1]}, refined bounds {', '.join(got[2:])}: as stated; integers with positive final weight in the last "
        f"interval that are not partners: {nonpartners}")
    assert pop.val[b][32] == 20
    x, k = 20, 0
    while x != 1: x = T(x); k += 1
    assert k == 6
    Ubh = {}
    for hh in range(1, t + 1):
        prev = set(pop.group(b, hh - 1)); join = [a for a in pop.group(b, hh) if a not in prev]
        if join:
            Ubh[hh] = pop.f[hh - 1][b] * sum(pop.f[hh - 1][a] for a in join if a < b)
            assert u.get(hh, 0) <= Ubh[hh] <= pop.f[hh - 1][b] * pop.omega(join)
            if hh == 28: join28 = join
    assert [Ubh[hh] for hh in (16, 25, 28)] == [Fr(80, 363), Fr(160, 363), Fr(144, 121)]
    lost = next(k for k in range(t + 1) if pop.f[k][1709] == 0)
    assert 1709 in join28 and 1709 in pop.G and F[1709] == 0 and lost == 6
    say(f"   Section 10.4 (b = 1814): T^32 b = 20, six steps from 1; U_bh = 80/363, 160/363, 144/121 at the three meeting times; "
        f"only the last exceeds 1/2; 1709 is a favorable member of the joining group at 28 whose weight is 0 from time {lost} on. "
        f"All times with a joining group: " + ", ".join(f"{hh}: {v}" for hh, v in sorted(Ubh.items())))
    n = 0
    for bb in cx.S:                                            # the exact rule and its two bounds, for every larger integer
        for hh in range(1, t + 1):
            prev = set(pop.group(bb, hh - 1)); join = [a for a in pop.group(bb, hh) if a not in prev]
            if not join: continue
            ub = F[bb] * sum(F[a] for a in join if a < bb)
            assert ub == sum(F[a] * F[bb] for a in cx.S if a < bb and cx.lab(a) == cx.lab(bb) and cx.h(a, bb) == hh)
            assert ub <= pop.f[hh - 1][bb] * sum(pop.f[hh - 1][a] for a in join if a < bb) <= pop.f[hh - 1][bb] * pop.omega(join)
            n += 1
    say(f"   Section 10.4, the rule u_bh <= U_bh <= f_(h-1)(b) omega(B'_h(b)): exact in all {n} cases (b, h) of this interval")
    assert Fr(6, 10000) + 2 * Fr(15, 100000) == Fr(9, 10000)
    return cx

def cover_lp(cx):
    """Proposition 10.1 as a linear program: the least cost of a fractional cover by products of whole groups"""
    from scipy.optimize import linprog
    import scipy.sparse as sp
    pop, t, F = cx.pop, cx.t, cx.F
    pos = [v for v in cx.S if F[v] > 0]; grp = {}
    for k in range(t + 1):
        for v in pos: B = frozenset(pop.group(v, k)); grp[B] = pop.omega(list(B))
    gl = list(grp); assert all(grp[B] > 0 for B in gl)
    mem = {v: [i for i, B in enumerate(gl) if v in B] for v in pos}
    def least(pairs):
        rect = {}; ri, ci = [], []
        for r, (x, y) in enumerate(pairs):
            for i in mem[x]:
                for j in mem[y]: ri.append(r); ci.append(rect.setdefault((i, j), len(rect)))
        A = sp.csr_matrix((-np.ones(len(ri)), (ri, ci)), shape=(len(pairs), len(rect)))
        cost = np.zeros(len(rect))
        for (i, j), k in rect.items(): cost[k] = float(grp[gl[i]] * grp[gl[j]])
        res = linprog(cost, A_ub=A, b_ub=-np.ones(len(pairs)), bounds=(0, None), method='highs')
        assert res.status == 0
        return res.fun, len(rect)
    whole, nrect = least(cx.pairs)
    assert abs(whole - float(cx.R)) <= 1e-7 * max(1.0, float(cx.R))
    E = [(x, y) for x, y in cx.pairs if x != y]; RE = float(sum(F[x] * F[y] for x, y in E))
    part = least(E)[0] if E else 0.0
    assert part >= RE - 1e-7
    return cx.t, len(cx.pairs), nrect, whole, float(cx.R), part, RE

def appendix_rows():
    rows = {0: (4, 32, 3, 1, 1, 0, Fr(1), Fr(0)), 14: (81, 7702, 81, 29, 69, 6, Fr(8231, 1089), Fr(779, 726)),
            70: (110, 121000, 110, 5, 11, 3, Fr(0), Fr(0)), 72: (199, 281449, 199, 10, 28, 3, Fr(256, 121), Fr(10, 11))}
    for t, (V, through, X, N, C, A, R, dist) in rows.items():
        x, c = cutoff_np(t); cx = Ctx(t, x); cnt = defaultdict(int)
        for v in range(1, V + 1):
            if cx.mark(v): cnt[cx.lab(v)] += 1
        assert V ** 3 // sum(n * n for n in cnt.values()) == through
        assert (x, cx.N, cx.C, cx.A, cx.R) == (X, N, C, A, R)
        assert sum(cx.F[a] * cx.F[b] for a, b in cx.pairs if a != b) == dist
    say("   the four rows of the table in Appendix B.1 that these sections quote (t = 0, 14, 70, 72): trial height, "
        "search range, X, N, C, A, R and the weight of the distinct pairs: as stated")

# ---------------------------------------------------------------------------------------------------------
# Section 11
RHO = Fr(216, 625)
def tail(cx, step):
    C = cx.C; n = 0
    a, b = 2 ** -1.5, 1.5 ** 1.5
    lhs = sqrt(1 + (step['Bp'] - step['D4']) / C)
    for rho in (Fr(1, 10), Fr(1, 4), Q, RHO, Fr(2, 5)):
        H = sum(g * g for i, g in cx.g.items() if g > rho * cx.nY[i])
        Rst = sum((Fr(99, 100) / (1 - rho) * max(g - rho * cx.nY[i], 0)) ** 2 for i, g in cx.g.items())
        r = float(rho)
        assert lhs <= a + sqrt(r * r * b * b + (1 - r * r) * H / C) + TOL
        assert lhs <= a + r * b + (1 - r) / 0.99 * sqrt(Rst / C) + TOL
        gg = sum(g * g for g in cx.g.values())
        assert gg <= rho ** 2 * cx.CY + (1 - rho ** 2) * H
        if rho >= Q:
            d = (rho - Q) / (1 - Q)
            assert cx.R <= d * d * cx.CY + (1 - d * d) * H
        if rho == RHO:
            assert Rst == (Fr(99, 100) / 409) ** 2 * sum(max(625 * g - 216 * cx.nY[i], 0) ** 2 for i, g in cx.g.items())
            keep = (H, Rst)
        n += 1
    return keep

def parts(pop, t, Y, F, mark, unbounded=False):
    """Section 11.2: the parts by the time h of the second odd input and the value there"""
    prt = defaultdict(list); single = []
    members = sorted(F) if unbounded else range(1, Y + 1)
    for v in members:
        odds = [i for i in range(t) if pop.val[v][i] & 1]
        if not odds: single.append(v); continue
        hh = odds[1] if len(odds) > 1 else t
        prt[(hh, pop.val[v][hh])].append((odds[0], v))
    cap = {}; sizes = defaultdict(int); possible = 0
    for (hh, vv), mem in prt.items():
        mem.sort(); xs = [x for _, x in mem]; js = [j for j, _ in mem]
        whole = lambda k, lab: sorted(x for x in pop.groups[k].get(lab, []) if unbounded or x <= Y)
        assert sorted(xs) == whole(hh, (vv, 1))
        assert all(3 * x == 2 ** hh * vv - 2 ** j for j, x in mem)
        full = [j for j in range(hh) if (2 ** hh * vv - 2 ** j) % 3 == 0 and (unbounded or (2 ** hh * vv - 2 ** j) // 3 <= Y)]
        assert js == full and all(b - a == 2 for a, b in zip(js, js[1:]))
        assert all(x1 == x0 - 2 ** j0 for (j0, x0), (_, x1) in zip(mem, mem[1:]))
        assert all(len({x % 3 for x in xs[i:i + 3]}) == 3 for i in range(len(xs) - 2))
        for idx, (j, x) in enumerate(mem):                    # the prefix through j is the whole group at time j + 1
            assert sorted(xs[:idx + 1]) == whole(j + 1, (2 ** (hh - j - 1) * vv, 1))
        k, r = divmod(len(mem), 3)
        assert all(F[x] == 0 for x in xs[:3 * k])
        fav = [x for x in xs[3 * k:] if x % 3 == 2]; assert len(fav) <= 1
        nfav = sum(1 for x in xs if x % 3 == 2); assert nfav == k + len(fav)
        for theta in (Q, RHO, Fr(1, 2), Fr(9, 10)):
            bth = max(nfav - theta * len(xs), 0) / (1 - theta)
            assert bth == (max(1 - r * theta - k * (3 * theta - 1), 0) / (1 - theta) if fav else 0)
        c = max(625 * nfav - 216 * len(xs), 0)
        assert c == ((max(409 - 23 * k, 0) if r == 1 else max(193 - 23 * k, 0)) if fav else 0)
        cap[(hh, vv)] = c; sizes[len(xs)] += 1; possible += bool(fav) and c > 0
    return prt, single, cap, sizes, possible

def tail_parts(cx):
    pop, t, Y, F = cx.pop, cx.t, cx.Y, cx.F
    prt, single, cap, sizes, possible = parts(pop, t, Y, F, cx.mark)
    b = defaultdict(int)
    for (hh, vv), mem in prt.items():
        x = mem[0][1]
        if cx.mark(x):
            assert len({cx.lab(y) for _, y in mem}) == 1
            b[cx.lab(x)] += cap[(hh, vv)]
    for v in single:
        if cx.mark(v): b[cx.lab(v)] += 409 if v in pop.G else 0
    delta = Fr(99, 100) / 409
    Rst = sum((delta * max(625 * g - 216 * cx.nY[i], 0)) ** 2 for i, g in cx.g.items())
    for i, g in cx.g.items(): assert max(625 * g - 216 * cx.nY[i], 0) <= b[i]
    assert Rst <= delta ** 2 * sum(x * x for x in b.values())
    return len(prt), sum(x * x for x in b.values()), sizes

def sec11_numbers():
    say("== Section 11")
    a, b = 1 / Decimal(8).sqrt(), (Decimal(27) / 8).sqrt(); rho = Decimal(216) / 625
    v1 = ((1 - a) ** 2 - rho ** 2 * b ** 2) / (1 - rho ** 2)
    v2 = (Decimal('0.99') * (1 - a - rho * b) / (1 - rho)) ** 2
    assert v1 > Decimal('0.01679') and v2 > Decimal('0.00030472')
    d = (RHO - Q) / (1 - Q)
    assert d == Fr(7, 825) and d ** 2 * Fr(5, 3) ** 3 + (1 - d ** 2) * Fr(56, 100000) < Fr(9, 10000)
    for u in range(0, 3334):                                   # the monotonicity used for odd X, on a grid of u = 1/X
        uu = u / 10000
        assert 0.16 < (1 - uu) / (3 + uu)
    say(f"   Corollary 11.2, numbers to 60 digits: ((1 - a)^2 - rho^2 b^2) / (1 - rho^2) = {v1:.10f} > 0.01679; "
        f"(0.99 (1 - a - rho b) / (1 - rho))^2 = {v2:.12f} > 0.00030472; d = 7/825 and "
        f"d^2 (5/3)^3 + (1 - d^2) 0.00056 = {float(d ** 2 * Fr(5, 3) ** 3 + (1 - d ** 2) * Fr(56, 100000)):.8f} < 0.0009")
    assert 625 - 216 == 409 and 625 - 432 == 193 and 3 * 216 - 625 == 23 and 2 * 409 ** 2 == 334562

def sec11_examples():
    X, C = cutoff_np(70); cx = Ctx(70, X); st = one_step(cx)
    assert (X, C, cx.Y, cx.A) == (110, 11, 165, 3) and len(cx.S) == 2
    assert sorted(cx.g) == [(4, 41), (5, 41)] and all(cx.g[i] == 1 and cx.nY[i] == 3 for i in cx.g)
    H, Rst = tail(cx, st); assert (H, Rst, cx.R) == (0, 0, 0)
    nparts, sumb, _ = tail_parts(cx); assert sumb == 334562
    say("   t = 70: X = 110, C = 11, Y = 165, A = 3; the labels (4, 41) and (5, 41), one favorable member among three each; "
        "H = R* = R = 0 with two favorable marked integers; sum of the b_i^2 = 334562: as stated")
    X, C = cutoff_np(72); cx = Ctx(72, X); st = one_step(cx)
    H, Rst = tail(cx, st); assert (X, C, H) == (199, 28, 9)
    say("   t = 72: X = 199, C = 28, H = 9: as stated")
    # the complete inverse group of Section 12.2
    t, top = 41, 11 * 2 ** 41 // 3 ** 18
    P = []
    for v in range(1, top + 1):
        x, j = v, 0
        for _ in range(t): j += x & 1; x = T(x)
        if (x, j) == (11, 18): P.append(v)
    class Inv:                                                  # the members only, grouped by their full labels
        def __init__(self):
            self.val = {}; self.groups = [defaultdict(list) for _ in range(t + 1)]
            for v in P:
                vs, x, j = [], v, 0
                for k in range(t + 1):
                    vs.append(x); self.groups[k][(x, j)].append(v); j += x & 1; x = T(x)
                self.val[v] = vs
    inv = Inv(); zero = {v: 0 for v in P}
    prt, single, cap, sizes, possible = parts(inv, t, None, zero, None, unbounded=True)
    fav = sum(1 for v in P if v % 3 == 2)
    assert not single and dict(sizes) == {1: 322, 2: 107, 3: 30, 4: 3} and fav == 233 and possible == 200
    mem = sorted(prt[(7, 1385)]); assert [x for _, x in mem] == [59093, 59092, 59088, 59072] and cap[(7, 1385)] == 386
    g5 = inv.groups[5][(4 * 1385, 1)]; assert sorted(g5) == [59088, 59092, 59093] and 625 * 1 - 216 * 3 < 0
    later = []
    for k in range(8, t + 1):
        x = inv.val[59072][k]; j = sum(inv.val[59072][i] & 1 for i in range(k)); B = inv.groups[k][(x, j)]
        if 625 * sum(1 for v in B if v % 3 == 2) - 216 * len(B) <= 0: later.append(k)
    assert later
    say(f"   the complete group with T^41 x = 11 and 18 odd steps: {len(P)} members, parts of sizes 1, 2, 3, 4 in numbers "
        f"322, 107, 30, 3; 233 members congruent to 2 modulo 3, of which 200 can still carry weight; the part (7, 1385) is "
        f"59093, 59092, 59088, 59072 with capacity 386, its first three a whole group at time 5 with capacity 0; the group of "
        f"59072 has capacity 0 at the times {later[0]} to {later[-1]} ({len(later)} times)")

# ---------------------------------------------------------------------------------------------------------
if __name__ == "__main__":
    tex = sys.argv[1] if len(sys.argv) > 1 else None
    sec5()
    cx14 = sec6_numbers(tex)
    sec7_constants()
    T3 = lambda v: v // 2 if v % 2 == 0 else (3 * v - 1) // 2
    lemma71(T, [(1, 2)], 3000, 40, "3v+1", count_stops=True)
    lemma71(T, [(1, 2)], 1500, 90, "3v+1")
    lemma71(T3, [(1,), (5, 7, 10), (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34)], 3000, 40, "3v-1")
    lemma71(T3, [(1,), (5, 7, 10), (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34)], 1500, 90, "3v-1")
    say("== Section 8")
    got = erase(cx14, 4, 2)
    assert got[:3] == (99, 70, 143)
    say(f"   Section 8.2 (t = 14, n = 4, Q = 2): 143 ordered pairs through Z, 99 touch a removed integer, E_4 = 70: as stated "
        f"(the bound of display (8.1) is {got[3]:.1f})")
    for Y, Qs in ((3101, (2, 8, 100, (12 + 1) ** 6)), (299, (Fr(3, 2), 2, 5))):
        for Qth in Qs:
            n, kept, worst = interval_bound(Y, Qth)
            say(f"   Section 8.3, Y = {Y}, n = {n}, Q = {Qth}: {kept} retained integers; the largest count in an interval "
                f"[b - 3D, b) is {worst:.3f} of the bound B_0 D^sigma")
    # every deadline from 0 to 90 at its cutoff
    say("== The populations at the cutoff, deadlines 0 to 90")
    tot = defaultdict(int); joint = []; big = []; lps = []
    for t in range(91):
        X, C = cutoff_np(t); cx = Ctx(t, X); assert cx.C == C
        st = one_step(cx); tot['used'] += st['used']
        if st['theta'] > tot['theta_max']: tot['theta_max'] = st['theta']; tot['theta_at'] = t
        tot['over'] += st['theta'] > 0.9; tot['joined'] += joined(cx)
        n, strict = separation(cx); tot['sep'] += n; tot['sep_strict'] += strict
        n, Bd = witnesses(cx, every_time=X <= 400); tot['wit'] += n; tot['Bd'] += Bd > 0
        tot['mergers'] += ledger(cx)
        j = sec5_joint(cx)
        if j: joint.append((t,) + j)
        for s in (0.95, 1.0): tot['cap'] += capacity(cx, s)
        for n_, Qth in ((4, 2), ((3 * cx.Y - 1).bit_length(), 2), ((3 * cx.Y - 1).bit_length(), 8), (2, Fr(5, 4))):
            erase(cx, n_, Qth, steps=X <= 400); tot['erase'] += 1
        tail(cx, st); tot['tail'] += 5
        npart, _, sizes = tail_parts(cx); tot['parts'] += npart; tot['maxpart'] = max(tot['maxpart'], max(sizes, default=0))
        tot['small'] += cx.small
        if t == 72: sec5_example(cx)
        if t in (14, 17, 20, 72, 75, 78): lps.append(cover_lp(cx))
        if X > 400: big.append((t, X))
    say(f"   Proposition 6.1: displays (6.1) and (6.2) at all 91 deadlines; the hypothesis of the numerical claim held at "
        f"{tot['used']} of them; largest overlap theta {tot['theta_max']:.3f}, at t = {tot['theta_at']} (theta > 0.9 at {tot['over']} deadlines)")
    say(f"   Theorem 6.2: the counting step in {tot['sep']} cases (eta, u); display (6.3) in the {tot['sep_strict']} cases "
        f"where A <= 0.017 sqrt C ({tot['small']} deadlines)")
    say(f"   Theorem 6.3: display (6.5) and each step of its proof at {tot['wit']} pairs (deadline, time); pairs first meeting "
        f"exactly at the deadline occur at {tot['Bd']} deadlines; the diagonal identity at every deadline")
    say(f"   Proposition 6.4: display (6.6), the weight of each joining pair of groups and the identity with signed excesses, "
        f"over {tot['mergers']} mergers of marked groups")
    lo = min(joint, key=lambda r: min(r[2], r[3]) / r[1])
    say(f"   display (5.3): both bounds at the {len(joint)} deadlines with distinct pairs; closest at t = {lo[0]}: "
        f"left side {lo[1]:.4f}, bounds {lo[2]:.4f} and {lo[3]:.4f}")
    say(f"   Section 7.3 and Theorem 7.3, first inequality, s = 0.95 and 1: {tot['cap']} cases (larger integer, s)")
    say(f"   Section 10.1: the bounds B_1 and B_2 on two disjoint families of increasing pairs and display (10.1), "
        f"in {tot['joined']} cases (deadline, way of splitting the pairs)")
    say(f"   Proposition 8.1: the count against display (8.1) in {tot['erase']} cases (deadline, n, Q), with each step of the "
        f"proof where X <= 400")
    say(f"   Theorem 11.1: displays (11.1) to (11.3) in {tot['tail']} cases (deadline, rho)")
    say(f"   Theorem 11.4: {tot['parts']} parts (largest size {tot['maxpart']}): the formula for the members, the order, "
        f"the residues, every prefix a whole group, zero weight on the first 3k, display (11.6) for four values of theta, "
        f"the integer capacities, and R* <= delta^2 sum b_i^2")
    say(f"   deadlines with X > 400 (fewer times and steps checked there): {big}")
    for r in lps:
        say(f"   Proposition 10.1 as a linear program, t = {r[0]}: {r[1]} pairs, {r[2]} products of two groups; least cost "
            f"{r[3]:.6f} against R = {r[4]:.6f}; for the distinct pairs alone {r[5]:.6f} against their weight {r[6]:.6f}")
    appendix_rows()
    say("== Cutoffs that are not the maximizer (the identities and the counting steps, which do not need the maximizer)")
    cases = withb = 0
    for t in (4, 6, 9, 12, 15, 20, 25):
        for X in (60, 150, 301):
            cx = Ctx(t, X, peak=False)
            one_step(cx); separation(cx); _, Bd = witnesses(cx); ledger(cx); capacity(cx, 1.0); tail_parts(cx); sec5_joint(cx)
            joined(cx)
            for n_, Qth in ((4, 2), (3, Fr(3, 2))): erase_count(cx, n_, Qth)
            cases += 1; withb += Bd > 0
    say(f"   {cases} pairs (deadline, cutoff): display (6.1), the count behind display (6.5) at every time, display (6.6), "
        f"the signed identity, Theorem 7.3, the parts of Theorem 11.4; pairs first meeting exactly at the deadline occur in {withb}")
    sec9_10()
    sec11_numbers()
    sec11_examples()
    say("all checks passed")
