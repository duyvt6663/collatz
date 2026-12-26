#!/usr/bin/env python3
"""Sections 21 to 23 of "Synchronized pairs in the Collatz map" (version 1.0, review candidate 3):
an independent check of the statements and of every number quoted there.

Usage: python3 sec21_23_check.py      (needs numpy; uses sec34_check.py, sec5_11_check.py and sec17_20_check.py beside it)

Written from the text of the paper alone. The paper's own programs were not read.
"""
import sys, random, itertools
from collections import defaultdict
from fractions import Fraction as Fr
from math import isqrt, sqrt, comb
import numpy as np
from sec34_check import Population
from sec5_11_check import cutoff_np
from sec17_20_check import T, lab, word, runs, W, complete_group, hcount, solutions, positions, Words

def say(*a): print(" ".join(str(x) for x in a), flush=True)

XI = {"3/8": Fr(3, 8), "17/50": Fr(17, 50)}
COEF = {"3/8": dict(A=9, B=9, a=36, b=22, c=2, w=90), "17/50": dict(A=5, B=2, a=15, b=11, c=1, w=80)}
def Lstar(name, l): return (8 * l // 3 + (1 if l > 0 else 0)) if name == "3/8" else -((-50 * l) // 17)
def passes(name, fav, size): return 8 * fav >= 3 * size if name == "3/8" else 50 * fav > 17 * size

def list_info(Dl, n):
    """For every member of a list with a common label at time n: runs, singleton or not, and for each of the two
    tests the first failing depth with its cell (None: the test passes at every depth)."""
    wd = {y: word(y, n) for y in Dl}; out = {}
    assert len(set(wd.values())) == len(Dl)                     # distinct members have distinct words
    for y in Dl:
        e = runs(wd[y]); J = len(e) - 1; single = all(e[i] < 2 * W(i) for i in range(J + 1)); fail = {}
        if J >= 2 and e[0] < 2 and e[1] < 2:
            l = 2 + e[0] + e[1]; assert wd[y][:l] in ((1, 1), (0, 1, 1), (1, 0, 1), (0, 1, 0, 1))
            for name in XI:
                fail[name] = None
                for j in range(l, n + 1):
                    cell = tuple(x for x in Dl if wd[x][:j] == wd[y][:j])
                    if not passes(name, sum(1 for x in cell if x % 3 == 2), len(cell)): fail[name] = (j, cell); break
        if single and n >= 9: assert J >= 2
        out[y] = (e, J, single, fail)
    return out

class Single:
    """Section 21 at a deadline t and a cutoff X: the lists D_lambda(U), the counts H, the two frequency tests."""
    def __init__(self, t, X):
        self.t, self.X, self.n = t, X, t - 1; self.Y = (3 * X + 1) // 2; self.u = defaultdict(int)
        for x in range(1, X + 1):
            z, b = lab(x, t)
            if z > 2: self.u[(z, b)] += 1
        self.C = sum(v * v for v in self.u.values()); self.N = sum(self.u.values())
        self.lists = {}; self.hc = {}; self.cache = {}
    def D(self, lam, U):
        if U not in self.lists:
            d = defaultdict(list)
            for y in range(1, U + 1): d[lab(y, self.n)].append(y)
            self.lists[U] = d
        return self.lists[U].get((lam[0], lam[1] - 1), [])
    def E(self, lam):
        if "half" not in self.cache:
            d = defaultdict(int)
            for v in range(1, self.X // 2 + 1): d[lab(v, self.n)] += 1
            self.cache["half"] = d
        return self.cache["half"].get(lam, 0)
    def Hn(self, lam, j):
        if j not in self.hc:
            d = defaultdict(int)
            for w in range(1, self.Y // 2 ** j + 1): d[lab(w, self.n - j)] += 1
            self.hc[j] = d
        return self.hc[j].get((lam[0], lam[1] - 1), 0)
    def Ct(self, U):
        d = defaultdict(int)
        for x in range(1, U + 1):
            z, b = lab(x, self.t)
            if z > 2: d[(z, b)] += 1
        return sum(v * v for v in d.values())
    def KC(self): return sum(len(self.D(lam, self.X)) ** 2 for lam in self.u)
    def survives(self, k): return all(lab(z, k)[0] > 2 for z, b in self.u)
    def info(self, lam):
        if lam not in self.cache: self.cache[lam] = list_info(self.D(lam, self.Y), self.n)
        return self.cache[lam]
    def G(self, lam, name):
        """The favorable singletons of D_lambda(Y) that pass the test at every depth."""
        return [y for y, (e, J, single, fail) in self.info(lam).items() if y % 3 == 2 and single and fail and fail[name] is None]

# =========================================================================================================
# Section 21
# =========================================================================================================
def member(n, z, e):
    """The starting integer with even runs e_0..e_J and endpoint z at time n (display (21.15)); a fraction if there is none."""
    J = len(e) - 1; tp = positions(e)
    return Fr(2 ** n * z, 3 ** J) - sum(Fr(2 ** tp[i - 1], 3 ** i) for i in range(1, J + 1))

def check_single(s, hs, tally, peak):
    t, X, Y, n, C, N = s.t, s.X, s.Y, s.n, s.C, s.N; pis = [2 * 3 ** (i - 1) for i in range(2, 40) if 2 * 3 ** (i - 1) <= n]
    KC = s.KC(); G = {name: {lam: s.G(lam, name) for lam in s.u} for name in XI}; uS = 0
    for lam, ul in s.u.items():
        z, b = lam; Dl = s.D(lam, Y); inf = s.info(lam); fav = [y for y in Dl if y % 3 == 2]; E = s.E(lam)
        assert ul == E + len(fav)                                                   # display (21.1)
        assert all(s.Hn(lam, j) == sum(1 for y in Dl if y % 2 ** j == 0) for j in (0, 2, 3, 6))
        assert set(G["3/8"][lam]) <= set(G["17/50"][lam])
        # the groups with fixed later runs and fixed parities of e_0, e_1 (proof of Lemma 21.5)
        grp = defaultdict(list)
        for y in Dl:
            e, J, single, fail = inf[y]
            if J >= 1 and e[0] // 2 + e[1] // 2 > 0: grp[(e[0] % 2, e[1] % 2, tuple(e[2:]))].append(y)
        alone = set()                                             # members that are alone in their group through Y
        for mem in grp.values():
            mem.sort(); es = [inf[y][0] for y in mem]; k = len(mem)
            if k == 1: alone.add(mem[0])
            assert [e[1] // 2 for e in es] == list(range(k))                        # an initial segment, by decreasing e_0
            assert all(mem[i + 1] - mem[i] == 2 ** (es[i][0] - 2) for i in range(k - 1))
            assert len({(mem[i + 1] - mem[i]) % 3 for i in range(k - 1)}) <= 1 and all((mem[i + 1] - mem[i]) % 3 for i in range(k - 1))
            assert sum(1 for y in mem if y % 3 == 2) <= -(-k // 3) and all(y % 4 == 0 for y in mem[:-1]) and (k > 1 or mem[0] % 4 == 0)
            if k >= 2: assert -(-k // 3) <= k // 2
            tally['groups'] += 1
        s.cache[('alone', lam)] = alone
        # Proposition 21.7: every favorable integer that is not a singleton goes to a multiple of four of the same list
        images = set(); S_l = 0
        for y in fav:
            e, J, single, fail = inf[y]
            if single: S_l += 1; continue
            if e[0] >= 2: img = y
            else:
                i = next(i for i in range(1, J + 1) if e[i] >= 2 * W(i)); e2 = list(e); e2[i] -= 2 * W(i); e2[0] += 2 * W(i)
                img = member(n, z, e2); assert img.denominator == 1 and img < y and img % 3 != 2; img = int(img)
            assert img in Dl and img % 4 == 0 and img not in images; images.add(img)
        assert ul - S_l <= E + s.Hn(lam, 2); tally['inj'] += len(images); uS += ul * S_l
    if peak and s.survives(t):                                   # Proposition 21.7 with the true ratio Y / X
        assert uS / C >= 1 - (2 ** -1.5 + (Y / X) ** 1.5 / 8) - 1e-12; tally['avail'] += 1
    for name, xi in XI.items():
        cf = COEF[name]; uG = sum(ul * len(G[name][lam]) for lam, ul in s.u.items()); G2 = sum(len(G[name][lam]) ** 2 for lam in s.u)
        pw = sum(ul * ul for lam, ul in s.u.items() if G[name][lam])
        assert uG * uG <= pw * G2 and G2 <= uG <= pw                                  # display (21.17)
        for h in hs:
            Yh = Y + 2 ** (h - 3); d2 = 0; E2 = R2 = U2 = 0; delta = 0
            for lam, ul in s.u.items():
                z, b = lam; inf = s.info(lam); E = s.E(lam); W0 = F = L = W1 = 0; cells = set(); g = len(G[name][lam]); rest = []
                for y, (e, J, single, fail) in inf.items():
                    if y % 3 != 2: continue
                    if e[0] >= h: W0 += 1
                    elif e[0] >= 2 or (J >= 1 and e[1] >= 2):
                        F += 1
                        if y in s.cache[('alone', lam)]:           # then its next member lies within 2^(h-3) and is counted at Y_h
                            nxt = y + 2 ** (e[0] - 2); assert e[0] >= 2 and Y < nxt <= Yh and nxt in s.D(lam, Yh); tally['next'] += 1
                    else:
                        assert J >= 2 and fail
                        if fail[name] is not None: L += 1; cells.add(fail[name])
                        elif single: rest.append(y)
                        else: W1 += 1; rest.append(y)
                d = len(s.D(lam, Yh)); R = s.Hn(lam, 2); U = s.Hn(lam, h) + sum(s.Hn(lam, P) for P in pis)
                assert ul == E + F + L + W0 + W1 + g and F + W0 <= R                    # display (21.12)
                assert W0 <= s.Hn(lam, h) and W1 <= sum(s.Hn(lam, P) for P in pis)      # display (21.13)
                assert d >= 2 * F + Lstar(name, L) + W0 + W1 + g                        # display (21.14)
                cl = sorted(cells); union = set().union(*[set(c[1]) for c in cl]) if cl else set()
                assert sum(len(c[1]) for c in cl) == len(union) >= Lstar(name, L)       # disjoint cells, original denominators
                assert sum(1 for y in union if y % 3 == 2) == L and not (union & set(rest))
                k = ul - g; Dq = 2 * F + (W0 + W1) + Lstar(name, L)
                assert cf['A'] * k * k + cf['B'] * k <= cf['a'] * E * E + cf['b'] * F * F + cf['c'] * Dq * Dq + cf['w'] * (W0 + W1) ** 2
                assert cf['A'] * k * k + cf['B'] * k <= cf['a'] * E * E + cf['b'] * R * R + cf['c'] * (d - g) ** 2 + cf['w'] * U * U
                d2 += d * d; E2 += E * E; R2 += R * R; U2 += U * U
                if T(z) <= 2: delta += d * d - len(s.D(lam, X)) ** 2
                tally['labels'] += 1
            CtY = s.Ct(Yh); assert d2 <= CtY - C + KC + delta                           # Lemma 21.4
            lhs = 2 * cf['A'] * uG - (cf['A'] + cf['c'] - cf['B']) * G2
            rhs = cf['A'] * C + cf['B'] * N - cf['a'] * E2 - cf['b'] * R2 - cf['w'] * U2 - cf['c'] * (CtY - C + KC + delta)
            assert lhs >= rhs; tally['thm'] += 1; tally['pos'] += rhs > 0               # display (21.11)
            if tally.get('tight') is None or lhs - rhs < tally['tight'][0]: tally['tight'] = (lhs - rhs, t, X, h, name)
            if peak and s.survives(t):                                                 # display (21.16) with the true ratios
                assert KC <= C and delta == 0 and 8 * E2 <= C and CtY * X ** 3 <= C * Yh ** 3
                for j in [2, h] + pis: assert sum(s.Hn(lam, j) ** 2 for lam in s.u) * X ** 3 * 8 ** j <= C * Y ** 3
                tally['norms'] += 1
    # display (21.6), with the count of Section 20 for the twelve words
    wds = Words(t, X); c = Fr(17, 50)
    for lam in s.u:
        both = wds.passing(lam, 1, 2, c)[1]; inf = s.info(lam)
        two = [y for y in both if inf[y][0][0] // 2 + inf[y][0][1] // 2 == 1]
        assert sorted(both) == sorted(G["17/50"][lam] + two)
        assert all(sum(W(i) * (inf[y][0][i] // (2 * W(i))) for i in range(inf[y][1] + 1)) == 1 for y in two); tally['two'] += len(two)
    tally['pops'] += 1

def sq_up(x): return Fr(1 + isqrt(10 ** 48 * x.numerator // x.denominator), 10 ** 24)

def sec21():
    say("== Section 21")
    tally = defaultdict(int); tally['tight'] = None
    pops = [(t, cutoff_np(t)[0], True) for t in range(10, 76)] + [(17, 100, False), (38, 4882, False), (12, 150, False), (20, 301, False), (30, 200, False)]
    for t, X, peak in pops:
        s = Single(t, X)
        if not s.C: continue
        hs = sorted({h for h in (3, 4, 5, 8, 9, 12) if h <= t - 1} | (set(range(3, t)) if t <= 17 else set()))
        check_single(s, hs, tally, peak)
    tg = tally['tight']
    say(f"   on {tally['pops']} populations (deadlines 10 to 75 at the maximizing cutoff, and five other cutoffs): display (21.1); the "
        f"groups of the proof of Lemma 21.5 ({tally['groups']} groups: an initial segment, steps 2^(j-2), residues that cycle, all "
        f"but the last divisible by four; {tally['next']} times a lone member of F has its next member counted at Y_h); Lemma 21.5, displays (21.12) to (21.14), with the failing cells disjoint and counted on "
        f"the original lists, for both tests and each h, {tally['labels']} cases (label, test, h); Lemma 21.4; display (21.17)")
    say(f"   Theorem 21.3, display (21.11): {tally['thm']} cases (population, test, h), the right side positive in {tally['pos']}; closest "
        f"case: left minus right = {tg[0]} at t = {tg[1]}, X = {tg[2]}, h = {tg[3]}, test {tg[4]}; display (21.16) with the true ratios "
        f"at the {tally['norms']} cases where the marked integers survive to time 2t")
    say(f"   display (21.6) on every label: the count for the twelve words is the count of singletons passing 17/50 plus {tally['two']} "
        f"passing members with A_1 = 1 in all, each in a class of exactly two; Proposition 21.7: the map to multiples of four is "
        f"injective ({tally['inj']} images) and u - S <= E + R on every label; its bound on the weight of singletons at the "
        f"{tally['avail']} maximizing cutoffs whose marked integers survive to time 2t")
    # Lemma 21.6
    want = {"3/8": (Fr(667, 6336), 18, 7315), "17/50": (Fr(1300337, 6600000), 26, 27405)}
    for name, xi in XI.items():
        cf = COEF[name]; A, B, a, b, c, w = (cf[k] for k in "ABabcw")
        gamma = Fr(1, a) + (1 - 2 * xi) ** 2 / b + xi ** 2 / c + (1 - xi) ** 2 / w; g0, k0, cnt0 = want[name]
        assert gamma == g0 and 1 / gamma >= A + Fr(B, k0 + 1) and 1 / gamma < A + Fr(B, k0)
        assert all(xi * Lstar(name, l) >= l for l in range(400))
        assert all(Lstar(name, l) == min(m for m in range(4 * l + 2) if (8 * l < 3 * m if name == "3/8" else 50 * l <= 17 * m)) for l in range(1, 200))
        cnt = 0; mn = None; beyond = 0
        for k in range(0, 61):
            for e in range(k + 1):
                for r in range(k - e + 1):
                    for l in range(k - e - r + 1):
                        j = k - e - r - l; D = 2 * r + j + Lstar(name, l); val = a * e * e + b * r * r + c * D * D + w * j * j - A * k * k - B * k
                        if k <= k0: cnt += 1; mn = val if mn is None else min(mn, val)
                        else: beyond += 1
                        assert val >= 0
        assert (cnt, mn) == (cnt0, 0) and cnt == comb(k0 + 4, 4)
    say(f"   Lemma 21.6: gamma = 667/6336 and 1300337/6600000; k_0 = 18 and 26 are the least values that work; 7315 and 27405 quadruples "
        f"with least value 0: as stated; the inequality also holds directly on all quadruples up to k = 60")
    # the constants of Theorem 21.1
    eta = Fr(3, 2) + Fr(1, 2 ** 21); v2 = eta ** 3; Rs = v2 / 64; tau = Fr(512, 262143)
    assert tau == Fr(1, 2 ** 9) / (1 - Fr(1, 2 ** 18)) and sum(Fr(1, 2 ** (3 * 3 ** (i - 1))) for i in range(2, 8)) <= tau
    Uh = lambda h: v2 * (Fr(1, 2 ** (3 * h)) + 2 * tau * sq_up(Fr(1, 2 ** (3 * h))) + tau ** 2)      # v^2 (2^(-3h/2) + tau)^2, rounded up
    Dh = lambda h: (eta + Fr(2 ** (h - 3), 2 ** 20)) ** 3
    U8 = v2 * (Fr(1, 2 ** 12) + tau) ** 2; assert U8 == Uh(8) or U8 <= Uh(8)
    alpha = Fr(4, 8) + Fr(22, 9) * Rs + Fr(2, 9) * Dh(8) + 10 * U8 - 1; beta = 5 - (Fr(15, 8) + 11 * Rs + Dh(8) - 1 + 80 * U8)
    assert alpha < Fr(379116, 10 ** 6) and beta > Fr(168408, 10 ** 6)
    xi = Fr(17, 50)
    rho = 1 - sq_up(Fr(1, 8)) - (1 - 2 * xi) * sq_up(v2 / 64) - xi * sq_up(v2 / 2 ** 27) - (1 - xi) * tau * sq_up(v2)
    Klow = (rho / xi) ** 2 - Dh(9) + 1
    assert rho > Fr(57053, 10 ** 5) and Klow > Fr(44046, 10 ** 5)
    theta = sq_up(Fr(1, 8)) + sq_up(v2 / 64); assert 1 - theta > Fr(41680, 10 ** 5)
    say(f"   Theorem 21.1, the constants in exact arithmetic: alpha = {float(alpha):.9f} < 0.379116, beta = {float(beta):.9f} > 0.168408, "
        f"rho > {float(rho):.9f} > 0.57053, K > {float(Klow):.8f} > 0.44046; Proposition 21.7: 1 - theta > {float(1 - theta):.8f} > 0.41680")
    # Section 21.9
    T1 = Fr(1, 2) - Fr(379116, 10 ** 6); score = lambda m: 2 * m - Fr(2, 9) * m * m
    assert T1 == Fr(120884, 10 ** 6) and score(Fr(6085, 10 ** 5)) < T1 < score(Fr(6086, 10 ** 5))
    assert Fr(370, 10 ** 5) < Fr(6085, 10 ** 5) ** 2 and T1 * Fr(9, 16) > Fr(6799, 10 ** 5) and T1 * Fr(9, 16) < Fr(6800, 10 ** 5)
    assert Fr(1, 26377) * 10 ** 4 > Fr(379116, 10 ** 6) > Fr(1, 26378) * 10 ** 4
    need = lambda M: max(Fr(44046, 10 ** 5), Fr(168408, 10 ** 6) + Fr(2) / M, 1 + Fr(9, 2) * (Fr(1) / M - Fr(379116, 10 ** 6)))
    for M, txt in ((3, "0.83507"), (4, "0.66840"), (5, "0.56840"), (6, "0.50174")): assert Fr(txt) <= need(M) < Fr(txt) + Fr(1, 10 ** 5)
    assert need(4) < Fr(8, 10)
    rng = random.Random(21); env = 0
    for trial in range(400):                                    # Proposition 21.8 on random variables in [0, 1]
        k = rng.randint(1, 6); wts = [rng.randint(1, 9) for _ in range(k)]; pr = [Fr(x, sum(wts)) for x in wts]
        zs = [Fr(rng.randint(0, 8), 8) if rng.random() < 0.7 else Fr(0) for _ in range(k)]
        m = sum(p_ * z for p_, z in zip(pr, zs)); s2 = sum(p_ * z * z for p_, z in zip(pr, zs)); pp = sum(p_ for p_, z in zip(pr, zs) if z > 0)
        assert m * m <= pp * s2 and s2 <= m <= pp
        Lb = Fr(rng.randint(0, 10), 10); Pb = Fr(rng.randint(1, 10), 10); nu = Fr(rng.randint(0, 6), 3); mu = 2 * nu + Fr(rng.randint(0, 6), 3)
        if m <= Lb and pp <= Pb:
            a = min(Fr(1), Lb / Pb); assert mu * m - nu * s2 <= Pb * (mu * a - nu * a * a); env += 1
    say(f"   Section 21.9: 0.120884; m > 0.06085, s > 0.00370, p > 0.06799; 2.6377; the row 0.83507, 0.66840, 0.56840, 0.50174 "
        f"(each the value rounded down); Proposition 21.8 on {env} random cases that meet its two constraints")
    # Proposition 21.9
    h = [1]
    for A in range(1, 200): h.append(h[-1] + h[A // 3])
    assert (h[13], h[14]) == (47, 54) and all(h[A] <= 2 * h[A - 1] for A in range(1, 200)) and all(h[A] == hcount(8, A) for A in range(0, 120))
    assert all(hcount(r, A) <= h[A] for r in range(0, 8) for A in range(0, 60)) and min(A for A in range(200) if h[A] >= 52) == 14
    assert sum(Fr(54 * 2 ** (A - 14), 8 ** A) for A in range(14, 400)) < Fr(72, 8 ** 14) and 72 * sq_up(v2) / 8 ** 14 < Fr(301, 10 ** 13)
    assert Fr(54, 2 ** 14) * Fr(1, 4 ** 14) / (1 - Fr(1, 4)) == Fr(72, 8 ** 14)
    say(f"   Proposition 21.9: the recurrence for h(A), h(13) = 47, h(14) = 54, h(A) <= 2 h(A - 1), the sum 72 v / 8^14 = "
        f"{float(72 * sq_up(v2) / 8 ** 14):.4e} < 3.01e-11: as stated")

# =========================================================================================================
# Section 22
# =========================================================================================================
def sec22():
    say("== Section 22")
    X, C = cutoff_np(17); s = Single(17, X); assert (X, C, s.C, s.N, s.Y) == (67, 27, 27, 15, 101) and 67 ** 3 // 27 == 11139
    for name in XI:
        G = {lam: s.G(lam, name) for lam in s.u}
        assert (sum(s.u[l] * len(G[l]) for l in s.u), sum(len(G[l]) ** 2 for l in s.u), sum(s.u[l] ** 2 for l in s.u if G[l])) == (17, 13, 27)
    assert lab(57, 17) == lab(59, 17) == (10, 9) and s.D((10, 9), 101) == [86, 87, 89]
    inf = s.info((10, 9)); assert all(inf[y][2] and inf[y][3]["3/8"] is None and inf[y][3]["17/50"] is None for y in (86, 89))
    wd = {y: word(y, 16) for y in (86, 87, 89)}
    for y in (86, 89):                                          # frequency one from the second odd step onward
        l = 2 + inf[y][0][0] + inf[y][0][1]; assert all([x for x in (86, 87, 89) if wd[x][:j] == wd[y][:j]] == [y] for j in range(l, 17))
    rows = {}
    for h in (3, 8):
        Yh = 101 + 2 ** (h - 3); KC = s.KC(); CtY = s.Ct(Yh)
        delta = sum(len(s.D(l, Yh)) ** 2 - len(s.D(l, 67)) ** 2 for l in s.u if T(l[0]) <= 2)
        E2 = sum(s.E(l) ** 2 for l in s.u); R2 = sum(s.Hn(l, 2) ** 2 for l in s.u); U2 = sum((s.Hn(l, h) + s.Hn(l, 6)) ** 2 for l in s.u)
        d2 = sum(len(s.D(l, Yh)) ** 2 for l in s.u)
        assert (KC, delta, E2, R2, U2) == (19, 25, 3, 1, 0)
        rows[h] = (Yh, CtY) + tuple(cf['A'] * 27 + cf['B'] * 15 - cf['a'] * E2 - cf['b'] * R2 - cf['w'] * U2 - cf['c'] * (CtY - 27 + KC + delta) for cf in (COEF["3/8"], COEF["17/50"]))
        if h == 3: assert d2 == 62 and CtY - 27 + KC == 44 and s.D((4, 8), 102) == [98, 99, 100, 101, 102] and lab(4, 1)[0] == 2
    assert rows == {3: (102, 52, 110, 40), 8: (133, 110, -6, -18)}
    assert 2 * 9 * 17 - 2 * 13 == 280 >= 110 and 2 * 5 * 17 - 4 * 13 == 118 >= 40
    s2 = Single(17, 100); assert s2.Y == 150 and s2.D((4, 8), 100) == [98, 99, 100] and s2.D((4, 8), 150) == [98, 99, 100, 101, 102] and lab(98, 16) == (4, 7)
    say("   t = 17, X = 67: N = 15, Y = 101, C m = 17, C s = 13, C p = 27 for both tests; the list {86, 87, 89}; K C = 19, Delta_h = 25, "
        "norms (3, 1, 0); the rows (102, 52, 110, 40) and (133, 110, -6, -18); the norm of d squared 62 against 44; the five members "
        "98 to 102; the figure with X = 100: as stated")
    s = Single(38, 4882); lam = (62, 20); Dl = s.D(lam, s.Y); inf = s.info(lam)
    assert s.Y == 7323 and s.u[lam] == 9 and sorted(x // 2 for x in range(1, 4883) if lab(x, 38) == lam and x % 2 == 0) == [2401, 2430, 2431]
    assert Dl == [7193, 7199, 7201, 7204, 7205, 7206, 7259, 7286, 7287, 7291, 7292, 7293, 7294, 7297, 7303, 7323]
    fav = [y for y in Dl if y % 3 == 2]; assert fav == [7193, 7199, 7205, 7259, 7286, 7292] and Fr(len(fav), len(Dl)) == Fr(3, 8)
    singles = [y for y in fav if inf[y][2]]; assert singles == [7193, 7199, 7259, 7286]
    first = {y: (2 + inf[y][0][0] + inf[y][0][1],) + tuple((len(c), sum(1 for x in c if x % 3 == 2)) for c in [inf[y][3]["3/8"][1]]) for y in singles}
    assert first == {7193: (3, (3, 1)), 7199: (2, (6, 2)), 7259: (2, (6, 2)), 7286: (3, (3, 1))}
    assert all(inf[y][3][name] is not None and inf[y][3][name][0] == first[y][0] for y in singles for name in XI)
    assert not s.G(lam, "3/8") and not s.G(lam, "17/50")
    both = Words(38, 4882).passing(lam, 1, 2, Fr(17, 50))[1]; assert sorted(both) == [7205, 7292]
    wd = {y: word(y, 37) for y in Dl}
    for y in (7205, 7292):
        e = inf[y][0]; assert sum(W(i) * (e[i] // (2 * W(i))) for i in range(len(e))) == 1 and e[0] // 2 + e[1] // 2 == 1
        l = 2 + e[0] + e[1]; assert all([x for x in Dl if wd[x][:j] == wd[y][:j]] == [y] for j in range(l, 38))
    say("   t = 38, X = 4882, label (62, 20): the three even parents, the sixteen images, six favorable, u = 9; the four favorable "
        "singletons fail both tests at their first depth with 1 of 3, 2 of 6, 2 of 6, 1 of 3; 7205 and 7292 are the two members "
        "with A_1 = 1 and are alone in their cells from the second odd step: as stated")
    # Proposition 22.1: the finite check, then the lists themselves at later times for the first example
    limits = []; tested = 0
    for t0, X0, z, b in ((17, 67, 10, 9), (38, 4882, 62, 20)):
        n0 = t0 - 1
        for j, V in ((b - 1, (3 * X0 + 1) // 2), (b, X0 // 2)):
            limits.append(V)
            for v in range(1, V + 1):
                end, cnt = lab(v, n0); r = cnt - j
                if r > 0: tested += 1; assert not (2 <= 3 ** r * (z + 1) - end <= 2 ** r)
    assert limits == [101, 33, 7323, 2441]
    t0, X0, z, b = 17, 67, 10, 9; n0 = 16; old = Single(17, 67); lam = (z, b)
    oldD = old.D(lam, 101); oldE = [v for v in range(1, 34) if lab(v, 16) == lam]; oinf = old.info(lam); cases = 0
    for a in range(0, 4):
        t = t0 + a; mod = 2 ** (a + t + 1); k0 = (-(z + 1) * pow(3 ** b, -1, mod)) % mod
        for k in (k0 if k0 else mod, k0 + mod, k0 + 5 * mod):
            Z = z + 3 ** b * k; assert (Z + 1) % mod == 0; Xn = X0 + 2 ** t0 * k; Yn = (3 * Xn + 1) // 2
            traj = [Z]
            for _ in range(a + t): assert traj[-1] & 1; traj.append(T(traj[-1]))                # the first a + t steps are odd
            assert min(traj) > 2 and Yn == 101 + 3 * 2 ** n0 * k and Xn // 2 == 33 + 2 ** n0 * k
            newD = [y for y in complete_group(n0 + a, traj[a], b - 1 + a) if y <= Yn]
            newE = [v for v in complete_group(n0 + a, traj[a], b + a) if v <= Xn // 2]
            assert newD == [v + 3 * 2 ** n0 * k for v in oldD] and newE == [v + 2 ** n0 * k for v in oldE]
            ninf = list_info(newD, n0 + a)
            for v in oldD:
                e, J, single, fail = oinf[v]; e2, J2, single2, fail2 = ninf[v + 3 * 2 ** n0 * k]
                assert e2 == e + [0] * a and single2 == single and (v % 3 == 2) == ((v + 3 * 2 ** n0 * k) % 3 == 2)
                assert {nm: (f_ is None) for nm, f_ in fail.items()} == {nm: (f_ is None) for nm, f_ in fail2.items()}
            assert Xn > 2 ** (3 * (t + 2)) or k < 2 ** (3 * (t + 2)); cases += 1
    for v in (7193, 7205, 7323, 2401):                          # the affine formula of the proof, with signed integers
        for k in (1, 2, 7):
            for j, Bm in ((19, 3 * 2 ** 37 * k), (20, 2 ** 37 * k)):
                end, cnt = lab(v, 37); r = cnt - j; Z = 62 + 3 ** 20 * k
                if r >= 0: assert lab(v + Bm, 37)[0] == 3 ** r * (Z + 1) + end - 3 ** r * 63
    say(f"   Proposition 22.1: display (22.1) never holds in the four ranges up to 101, 33, 7323, 2441 ({tested} integers with r > 0). "
        f"For the first example the new lists were listed in full for a = 0 to 3 and three values of k each ({cases} cases): they "
        f"are the old lists translated, the first a + t steps of Z are odd, and every singleton and frequency decision is unchanged")

# =========================================================================================================
# Section 23
# =========================================================================================================
def opt_bound(cs, us, ds, t):
    """Display (4.11): the largest sum c_i z_i with 0 <= z_i <= u_i and every prefix sum at most d_i (c nondecreasing)."""
    P = Fr(0)
    for i in range(1, t + 1): P = min(Fr(ds[i]), P + us[i])
    tot = Fr(0); suffix = Fr(0); nxt = Fr(0)
    for i in range(t, 0, -1):
        suffix += us[i]; cur = min(P, suffix); tot += cs[i] * (cur - nxt); nxt = cur
    return tot

def psi(v): k = v.numerator // v.denominator; return k * (2 * v - k - 1)

class Joint:
    """Section 23.1 and 23.2 at a deadline t and a cutoff X, with the weights of Section 2."""
    def __init__(self, t, X):
        self.t, self.X = t, X; self.Y = (3 * X + 1) // 2; self.Z = 501 * self.Y // 500
        self.pop = Population(t, self.Y, self.Z); self.s = Single(t, X); self.F = self.pop.f[t]
        self.Set = {v for v in self.pop.G if self.pop.val[v][t] > 2}; self.side = {}
    def tree_bound(self, y0, allowed):
        """Section 23.3: the root bound of display (13.1) on the merger tree, original quotas, allowed leaves only."""
        pop = self.pop; memo = {}
        def U(k, lb):
            if (k, lb) not in memo:
                B = pop.groups[k][lb]
                memo[(k, lb)] = (Fr(1) if B[0] in allowed else Fr(0)) if k == 0 else \
                    min(pop.omega(B), sum(U(k - 1, kl) for kl in {pop.label(v, k - 1) for v in B}))
            return memo[(k, lb)]
        return U(self.t, pop.label(y0, self.t))
    def partner_data(self, a):
        if a not in self.side:
            pop, t, F = self.pop, self.t, self.F
            cs = [None] + [F[a] ** 2 / pop.f[i - 1][a] for i in range(1, t + 1)]; us = [None]; kids = [None]; ds = [0]
            for i in range(1, t + 1):
                prev = set(pop.group(a, i - 1)); child = [v for v in pop.group(a, i) if v not in prev]
                us.append(pop.omega(child)); kids.append(child); ds.append(int(min(Fr(self.Y - a), pop.A(a, i)) // 3))
            assert all(cs[i] <= cs[i + 1] for i in range(1, t))
            self.side[a] = (cs, us, kids, ds)
        return self.side[a]
    def run(self, P_lam, tree=False):
        pop, s, F, t, Set, Y = self.pop, self.s, self.F, self.t, self.Set, self.Y; C = s.C
        P = set().union(*P_lam.values()) if P_lam else set()
        m = Fr(sum(ul * len(P_lam[lam]) for lam, ul in s.u.items()), C); p = Fr(sum(ul * ul for lam, ul in s.u.items() if P_lam[lam]), C)
        Lbar = defaultdict(Fr); Hbar = defaultdict(Fr); sumL2 = Fr(0); dnum = Fr(0); capW = Fr(0)
        for lam, ul in s.u.items():
            z, b = lam; Fl = [y for y in s.D(lam, Y) if y % 3 == 2]; Pl = P_lam[lam]; assert Pl <= set(Fl)
            Wl = sum(F[y] for y in Fl if y in Set); Hl = sum(F[y] for y in Pl if y in Set)
            if T(z) <= 2: assert Wl == 0 == Hl
            elif Fl:
                prev = pop.group(Fl[0], t - 1); cur = pop.group(Fl[0], t)
                den = sum(pop.omega(pop.groups[t - 1][kl]) for kl in {pop.label(v, t - 1) for v in cur})
                assert Wl == pop.omega(prev) * (pop.omega(cur) / den if den else 1)                      # display (23.1)
                assert set(Fl) == {v for v in prev if v in pop.G} and all(v in Fl for v in prev if pop.f[t - 1][v] > 0)
            rest = [y for y in Fl if y not in Pl]; B = Fr(len(rest))
            if tree and rest and T(z) > 2:
                B2 = self.tree_bound(Fl[0], set(rest)); assert B2 <= B; B = B2
            assert sum(F[y] for y in rest if y in Set) <= B                                              # B bounds the weight left out
            L = max(Wl - B, Fr(0)); assert 0 <= L <= Hl <= len(Pl)
            if not tree: assert len(Pl) - L == min(Fr(len(Pl)), len(Fl) - Wl)
            dnum += ul * (len(Pl) - L); sumL2 += L * L; capW += min(Wl, Fr(len(Pl)))
            if T(z) > 2: sig = (T(z), b - 1 + (z & 1)); Lbar[sig] += L; Hbar[sig] += Hl
        d = dnum / C; live = sorted(v for v in P & Set if F[v] > 0)
        direct = defaultdict(Fr)
        for y in P & Set: direct[pop.label(y, t)] += F[y]
        assert {k: v for k, v in Hbar.items() if v} == {k: v for k, v in direct.items() if v}
        RP = sum(v * v for v in Hbar.values()); DeltaP = sum(F[y] ** 2 for y in P & Set)
        EP = [(a, b_) for a in live for b_ in live if a < b_ and pop.label(a, t) == pop.label(b_, t)]
        REP = sum(F[a] * F[b_] for a, b_ in EP); assert RP == DeltaP + 2 * REP
        UP = Uall = Fr(0)
        for a in live:
            cs, us, kids, ds = self.partner_data(a)
            uP = [None] + [min(us[i], Fr(sum(1 for v in kids[i] if v in P and v > a))) for i in range(1, t + 1)]
            zj = defaultdict(Fr); act = Fr(0)
            for a2, b2 in EP:
                if a2 == a: h = pop.first_meeting(a, b2); zj[h] += pop.f[h - 1][b2]; act += F[a] * F[b2]; assert b2 in kids[h]
            tot = Fr(0)
            for i in range(1, t + 1): tot += zj.get(i, 0); assert zj.get(i, 0) <= uP[i] and tot <= ds[i]
            Ua = opt_bound(cs, uP, ds, t); Ufull = opt_bound(cs, us, ds, t); assert act <= Ua <= Ufull
            UP += Ua; Uall += Ufull
        J = (DeltaP + 2 * UP) / C; sumLbar2 = sum(v * v for v in Lbar.values())
        if p > 0: assert (m - d) ** 2 / p <= sumL2 / C <= sumLbar2 / C <= RP / C <= J                    # display (23.4)
        else: assert m == 0
        assert d >= 0 and float(m) <= float(d) + sqrt(float(p * J)) + 1e-12
        assert sum(psi(v) for v in Lbar.values()) <= 2 * REP <= 2 * UP                                   # display (23.5)
        assert all(psi(Hbar[i]) <= Hbar[i] ** 2 - sum(F[y] ** 2 for y in P & Set if pop.label(y, t) == i) for i in Hbar)
        assert DeltaP <= sum(Hbar.values()) <= capW
        return dict(m=m, p=p, d=d, J=J, RP=RP, DeltaP=DeltaP, REP=REP, UP=UP, Uall=Uall, sumL2=sumL2, sumLbar2=sumLbar2, EP=EP,
                    psi=sum(psi(v) for v in Lbar.values()))

def graph(t, V, r):
    """The graph of Section 23.6 at a deadline t, a cutoff V and a ratio r."""
    u = defaultdict(list); lists = defaultdict(list)
    for x in range(1, V + 1):
        z, b = lab(x, t)
        if z > 2: u[(z, b)].append(x)
        lists[lab(x, t - 1)].append(x)
    xs = {lam: lists.get((lam[0], lam[1] - 1), []) for lam in u}
    I = sum(len(v) ** 2 for v in xs.values()); A = sum(len(xs[lam]) ** 2 for lam in u if T(lam[0]) <= 2); Er = 0; edges = {}; exc = []
    for lam in u:
        if not xs[lam] or T(lam[0]) <= 2: continue
        if max(u[lam]) > r * max(xs[lam]): Er += len(xs[lam]) ** 2; exc.append(lam); continue
        tgt = (T(lam[0]), lam[1] - 1 + (lam[0] & 1))
        assert tgt in u and all(y in u[tgt] for y in xs[lam]) and max(u[lam]) <= r * max(u[tgt])     # the lists lie in the target
        edges[lam] = tgt
    into = defaultdict(list)
    for src, tgt in edges.items(): into[tgt].append(src)
    for tgt, srcs in into.items():                               # disjoint lists entering one vertex
        allm = [y for sl in srcs for y in xs[sl]]; assert len(allm) == len(set(allm)) and sum(len(xs[sl]) ** 2 for sl in srcs) <= len(u[tgt]) ** 2
    sources = [lam for lam in u if lam not in into]; L = len(sources); H = sum(len(u[lam]) ** 2 for lam in sources)
    CV = sum(len(v) ** 2 for v in u.values()); assert I - A - Er <= CV - H                           # display (23.7)
    depth = {}
    for lam in u:
        dd, cur = 0, lam
        while cur in edges: cur = edges[cur]; dd += 1; assert dd <= len(u)
        depth[lam] = dd
    per = defaultdict(int)
    for lam, dd in depth.items(): per[dd] += 1
    assert not per or max(per.values()) <= L
    return dict(u=u, xs=xs, I=I, A=A, Er=Er, CV=CV, H=H, L=L, edges=edges, targets=len(into), depth=depth, N=sum(len(v) for v in u.values()), exc=exc)

def sec23():
    say("== Section 23")
    rng = random.Random(23); runs_ = 0; pops = 0; treegain = 0
    for t, X in [(t, cutoff_np(t)[0]) for t in list(range(10, 61)) + [66, 72]] + [(17, 100), (12, 150), (20, 301), (9, 200)]:
        jt = Joint(t, X); s = jt.s
        if not s.C: continue
        Fl = {lam: [y for y in s.D(lam, jt.Y) if y % 3 == 2] for lam in s.u}
        sels = [{lam: set(s.G(lam, name)) for lam in s.u} for name in XI] + [{lam: set(Fl[lam]) for lam in s.u}, {lam: set() for lam in s.u}] + \
               [{lam: {y for y in Fl[lam] if rng.random() < q} for lam in s.u} for q in (0.3, 0.7)]
        for sel in sels:
            r1 = jt.run(sel); r2 = jt.run(sel, tree=True); runs_ += 2
            assert r2['sumL2'] >= r1['sumL2'] and r2['d'] <= r1['d']; treegain += r2['sumL2'] > r1['sumL2']
        pops += 1
    say(f"   Theorem 23.1 on {pops} populations with six selections each (the singletons passing either test, all favorable images, "
        f"none, two random ones), each with the elementary bound and with the tree bound of Section 23.3 ({runs_} runs): display "
        f"(23.1), 0 <= L <= H <= g', R_P = Delta_P + 2 R_(E_P), the partner bounds behind display (23.3), displays (23.4) and (23.5); "
        f"the tree bound never falls below the true weight left out and raised the sum of L^2 in {treegain} runs")
    # the two examples of Section 23.4
    jt = Joint(17, 67); s = jt.s; sel = {lam: set(s.G(lam, "3/8")) for lam in s.u}; r = jt.run(sel); F = jt.F
    assert (s.C, r['m'] * 27, r['p'] * 27, r['DeltaP'], 2 * r['REP'], r['RP']) == (27, 17, 27, Fr(5636, 1089), Fr(32, 33), Fr(6692, 1089))
    assert r['EP'] == [(86, 89)] and jt.pop.first_meeting(86, 89) == 11 and (F[86], F[89]) == (Fr(16, 33), 1)
    assert r['sumLbar2'] == Fr(6692, 1089) and r['DeltaP'] + 2 * r['Uall'] == Fr(7748, 1089) and r['DeltaP'] + 2 * r['UP'] == Fr(6692, 1089)
    X, C = cutoff_np(72); jt = Joint(72, X); s = jt.s; sel = {lam: set(s.G(lam, "3/8")) for lam in s.u}; r = jt.run(sel); F = jt.F; pop = jt.pop
    assert (X, s.C, r['m'] * 28, r['p'] * 28, r['DeltaP'], 2 * r['REP'], r['RP']) == (199, 28, 11, 19, Fr(146, 121), Fr(10, 11), Fr(256, 121))
    lam = (5, 42); Dl = s.D(lam, 299); Fl = [y for y in Dl if y % 3 == 2]
    assert (jt.Y, jt.Z, s.u[lam]) == (299, 299, 4) and Dl == [290, 291, 292, 293, 294, 299] and Fl == [290, 293, 299] and sel[lam] == {290, 299}
    assert sorted(y for l in s.u for y in sel[l] if y in jt.Set and F[y] > 0) == [290, 299]
    assert pop.omega(pop.group(290, 71)) == Fr(16, 11) == sum(F[y] for y in Fl) and r['sumLbar2'] == Fr(25, 121) and r['psi'] == 0
    assert sorted(pop.group(293, 5)) == [292, 293, 294] and pop.omega(pop.group(293, 5)) == 0 and F[293] == 0
    assert jt.tree_bound(290, {293}) == 0
    r2 = jt.run(sel, tree=True)
    assert r2['sumLbar2'] == Fr(256, 121) == r2['RP'] and r2['psi'] == Fr(10, 11) == 2 * r2['REP'] and psi(Fr(16, 11)) == Fr(10, 11) and psi(Fr(5, 11)) == 0
    assert sorted((F[290], F[299])) == [Fr(5, 11), 1] and pop.first_meeting(290, 299) == 15 and Fr(256, 121) / Fr(25, 121) == Fr(256, 25)
    say("   the two examples: t = 17: C m = 17, C p = 27, 5636/1089, 32/33, 6692/1089, the pair (86, 89) meeting at 11 with weights "
        "16/33 and 1, the bound 7748/1089 with all incoming quotas and 6692/1089 with eligible partners; t = 72: C m = 11, C p = 19, "
        "146/121, 10/11, 256/121, the label (5, 42), 25/121 with the elementary bound, 256/121 and 10/11 with the earlier quota of "
        "the group {292, 293, 294}, weights 5/11 and 1 meeting at 15: as stated")
    # Corollary 23.2, the example
    x = (Fr(22, 1000) + Fr(4, 100)) / Fr(1, 4); val = Fr(1, 4) * (2 * x - Fr(2, 9) * x * x)
    assert Fr(1, 4) * Fr(64, 10 ** 4) == Fr(4, 100) ** 2 and Fr(22, 1000) + Fr(4, 100) == Fr(62, 1000) and val == Fr(16957, 140625) < Fr(120884, 10 ** 6)
    assert 2 * Fr(62, 1000) - Fr(2, 9) * Fr(62, 1000) ** 2 > Fr(120884, 10 ** 6)
    say("   Corollary 23.2, the example: 0.062, 16957/140625 < 0.120884, and 0.062 alone allows more than 0.120884: as stated")
    # Theorem 23.3
    g = graph(28, 501, Fr(103, 150))
    assert (len(g['edges']), g['targets'], g['CV'], g['I'], g['A'], g['Er'], g['H']) == (60, 59, 760, 748, 49, 49, 104)
    assert g['I'] - g['A'] - g['Er'] == 650 and g['CV'] - g['H'] == 656 and g['I'] - g['A'] == 699 > 656
    cases = peaks = 0; closest = None
    for t in list(range(10, 76)):
        X, C = cutoff_np(t)
        for V in sorted({X, 4 * X // 5, X // 2}):
            if V < 1: continue
            for r in (Fr(1, 2), Fr(103, 150), Fr(4, 5), Fr(19, 20)):
                g = graph(t, V, r); cases += 1
                if not g['N']: continue
                D = C * (V / X) ** 3; sv = float(r) ** 1.5; alpha = (1 - sv) / (1 + sv); maxd = max(g['depth'].values())
                pj = [sum(len(g['u'][lam]) ** 2 for lam in g['u'] if g['depth'][lam] == j) / D for j in range(maxd + 1)]
                assert all(sum(pj[i:]) <= sv ** (2 * i) * (1 + 1e-12) for i in range(maxd + 1))          # the tails
                assert all(max(g['u'][lam]) <= float(r) ** g['depth'][lam] * V for lam in g['u'])
                assert g['N'] <= sqrt(g['L'] * D) * sum(sqrt(x) for x in pj) * (1 + 1e-12)
                assert g['H'] >= g['L'] >= alpha * g['N'] ** 2 / D * (1 - 1e-12); peaks += 1               # display (23.8)
                if V == X:
                    M = C / g['N']; lhs = 1 - g['I'] / C + (g['A'] + g['Er']) / C; assert lhs >= alpha / M ** 2 * (1 - 1e-12)   # display (23.9)
                    if closest is None or lhs - alpha / M ** 2 < closest[0]: closest = (lhs - alpha / M ** 2, t, float(r))
                for lam in g['exc']:                                                                    # the last assertion
                    a = max(g['u'][lam])
                    for y in g['xs'][lam]:
                        Ay = Fr(2 ** (t - 1), 3 ** (lam[1] - 1)) * lam[0] - y
                        assert a + Fr(2 ** t, 3 ** lam[1]) * lam[0] - a == Fr(2, 3) * (y + Ay) and (r <= Fr(2, 3) or Ay > (Fr(3, 2) * r - 1) * y)
    for t, V in ((20, 301), (15, 200), (33, 1000), (9, 64)):
        for r in (Fr(1, 3), Fr(103, 150), Fr(9, 10)): graph(t, V, r); cases += 1
    sv = Fr(103, 150) ** 3; assert sv < (Fr(726, 1274)) ** 2 and Fr(3, 2) * Fr(103, 150) - 1 == Fr(3, 100)
    low = lambda M: Fr(274, 1000) / M ** 2 + Fr(9, 2) * (1 / M - Fr(379116, 10 ** 6))
    assert low(Fr(26972, 10 ** 4)) > 0 > low(Fr(26973, 10 ** 4)) and all(low(Fr(k, 100)) > low(Fr(k + 1, 100)) for k in range(100, 270))
    say(f"   Theorem 23.3: display (23.7), disjoint lists into each vertex, at most L vertices at each depth, in {cases} cases (deadline, "
        f"cutoff, r); at the maximizing cutoff with V <= X the tail bounds and display (23.8) in {peaks} cases, display (23.9) at V = X "
        f"(closest: {closest[0]:.4f} at t = {closest[1]}, r = {closest[2]:.3f}); the correction bound on every list counted in E_r")
    say("   the example t = 28, V = 501, r = 103/150: 60 edges entering 59 vertices, C = 760, I = 748, A = E_r = 49, H = 104, "
        "650 <= 656 and 699 > 656; Corollary 23.4: alpha_r > 0.274, the bound positive at M = 2.6972 (negative at 2.6973) and "
        "decreasing, 3 r / 2 - 1 = 0.03: as stated")
    # Proposition 23.6
    def b_count(t, start=1):
        cur = np.arange(start, start + 2 ** t + 1, dtype=object if t > 40 else np.int64); J = np.zeros(len(cur), dtype=np.int64)
        for _ in range(t):
            odd = (cur & 1).astype(bool); J += odd; cur = np.where(odd, (3 * cur + 1) >> 1, cur >> 1)
        return int(np.sum((cur[:-1] != cur[1:]) | (J[:-1] != J[1:])))
    def b_big(t, chunk=1 << 22):                                # the same count in blocks, for larger t
        total = 0
        for start in range(1, 2 ** t + 1, chunk):
            m = min(chunk, 2 ** t + 1 - start); cur = np.arange(start, start + m + 1, dtype=np.int64); J = np.zeros(m + 1, dtype=np.int64)
            for _ in range(t):
                odd = (cur & 1).astype(bool); J += odd; cur = np.where(odd, (3 * cur + 1) >> 1, cur >> 1)
            total += int(np.sum((cur[:-1] != cur[1:]) | (J[:-1] != J[1:])))
        return total
    bt = {t: b_count(t) for t in range(1, 21)}; big = {t: b_big(t) for t in (20, 23, 26)}; assert big[20] == bt[20]
    assert bt[17] == 79967 and all(b_count(t, 1 + 2 ** t) == bt[t] == b_count(t, 1 + 5 * 2 ** t) for t in range(1, 13))
    nb = 0
    for t, X in [(t, cutoff_np(t)[0]) for t in range(1, 21)] + [(t, X) for t in (3, 5, 8, 10, 12) for X in (20, 100, 777, 5000, 20001)]:
        u = defaultdict(int); marked = []
        for x in range(1, X + 1):
            if lab(x, t)[0] > 2: u[lab(x, t)] += 1; marked.append(x)
        C = sum(v * v for v in u.values()); N = len(marked)
        if not C: continue
        At = sum(1 for x in marked if x < X and lab(x, t) != lab(x + 1, t)); eps = 1 if lab(X, t)[0] > 2 else 0; k, r = divmod(X - 1, 2 ** t)
        assert Fr(3 * N - C, 2) - eps <= At <= k * bt[t] + min(r, bt[t]); nb += 1
        if (t, X) == (17, 67): assert (Fr(3 * N - C, 2) - eps, At) == (8, 10)
    ratio = [bt[t] / 2 ** t * sqrt(t) for t in (5, 10, 15, 20)]
    say(f"   Proposition 23.6 in {nb} cases; t = 17, X = 67: lower bound 8, count 10, b_17 = 79967: as stated; the failures are periodic "
        f"modulo 2^t (two further periods for t up to 12)")
    say("   beyond the text: b_t / 2^t at t = 5, 10, 15, 20, 23, 26 is " + ", ".join(f"{bt[t] / 2 ** t:.4f}" for t in (5, 10, 15, 20))
        + ", " + ", ".join(f"{big[t] / 2 ** t:.4f}" for t in (23, 26)) + "; times sqrt(t): "
        + ", ".join(f"{x:.3f}" for x in ratio) + ", " + ", ".join(f"{big[t] / 2 ** t * sqrt(t):.3f}" for t in (23, 26))
        + f" (b_26 = {big[26]}); the product is still rising, so the range where the proportion is of order t^(-1/2) lies beyond t = 26")

if __name__ == "__main__":
    sec21()
    sec22()
    sec23()
    say("all checks passed")
