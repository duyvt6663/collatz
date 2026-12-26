#!/usr/bin/env python3
"""Section 24 of "Synchronized pairs in the Collatz map" (version 1.0, review candidate 3):
an independent check of the statements and of every number quoted there.

Usage: python3 sec24_check.py      (uses sec5_11_check.py, sec17_20_check.py and sec21_23_check.py beside it)

Written from the text of the paper alone. The paper's own programs were not read.
"""
import sys, random, itertools
from collections import defaultdict
from fractions import Fraction as Fr
from math import isqrt, sqrt, log, comb
from sec5_11_check import cutoff_np
from sec17_20_check import T, lab, word, runs, W, complete_group, positions
from sec21_23_check import list_info, XI, Lstar, passes

def say(*a): print(" ".join(str(x) for x in a), flush=True)
def sq_up(x, digits=24): return Fr(1 + isqrt(10 ** (2 * digits) * x.numerator // x.denominator), 10 ** digits)
def PI(r): return 2 if r == 0 else 2 * 3 ** (r - 1)

# the coefficients of Section 24.2
COEF2 = {"17/50": (Fr(183, 40), Fr(177, 40), 7), "3/8": (Fr(389, 100), Fr(511, 100), 5)}
TAU = Fr(5, 2)

# =========================================================================================================
# Sections 24.1 and 24.2 on ordinary populations (the statements that need no hypothesis)
# =========================================================================================================
class Levels:
    """A deadline t and a cutoff X, with the lists D_lambda(V) and the tests in the original list D_lambda(Y)."""
    def __init__(self, t, X):
        self.t, self.X, self.n = t, X, t - 1; self.Y = (3 * X + 1) // 2; self.mem = defaultdict(list)
        for x in range(1, X + 1):
            z, b = lab(x, t)
            if z > 2: self.mem[(z, b)].append(x)
        self.C = sum(len(v) ** 2 for v in self.mem.values()); self.lists = {}; self.cache = {}
    def D(self, lam, U):
        if U not in self.lists:
            d = defaultdict(list)
            for y in range(1, U + 1): d[lab(y, self.n)].append(y)
            self.lists[U] = d
        return self.lists[U].get((lam[0], lam[1] - 1), [])
    def info(self, lam):
        if lam not in self.cache: self.cache[lam] = list_info(self.D(lam, self.Y), self.n)
        return self.cache[lam]
    def survives(self, k): return all(lab(z, k)[0] > 2 for z, b in self.mem)

def check_levels(pop, rho, tally):
    t, X, Y, n = pop.t, pop.X, pop.Y, pop.n; pis = [PI(r) for r in range(2, 40) if PI(r) <= n]
    assert all(len(pop.D(lam, X)) ** 2 >= 0 for lam in pop.mem)
    for i in range(0, 4):
        Xi = X >> i; Yi = (3 * Xi + 1) // 2; Zi = min(Y, int(rho * Yi)); top = max(Yi + 64, Zi)
        if Xi < 1: break
        sums = {name: dict(Phi_u=Fr(0), Phi_e=Fr(0), r2=0, j2=0, d2=0, uh=0) for name in XI}
        for lam, members in pop.mem.items():
            z, b = lam; inf = pop.info(lam); ui = sum(1 for x in members if x <= Xi); e = sum(1 for x in members if x <= Xi and x % 2 == 0)
            fav = [y for y in inf if y % 3 == 2 and y <= Yi]
            assert ui == e + len(fav) and all((2 * y - 1) // 3 <= Xi for y in fav)            # the odd parents through X_i
            assert ui == sum(1 for x in members if x <= Xi and x % 2 == 0) + sum(1 for y in pop.D(lam, Yi) if y % 3 == 2)
            rr = jj = 0; singles = []
            for y in fav:
                ee, J, single, fail = inf[y]
                if single: singles.append(y)
                elif ee[0] < 9 and (ee[0] >= 2 or (J >= 1 and ee[1] >= 2)): rr += 1
                else: jj += 1
            Hp = lambda p: sum(1 for y in pop.D(lam, Yi) if y % 2 ** p == 0)
            four = [y for y, (ee, J, single, fail) in inf.items() if J >= 2 and ee[0] < 2 and ee[1] < 2]
            bi = sum(1 for y in four if y % 3 != 2 and y <= Zi); d = len(pop.D(lam, top)); si = len(singles)
            assert rr <= Hp(2) and jj <= Hp(9) + sum(Hp(p) for p in pis)                       # Lemma 24.3, second line
            for name in XI:
                A, B, f = COEF2[name]; gi = sum(1 for y in singles if inf[y][3][name] is None)
                lmax = max(l for l in range(0, bi + 2) if Lstar(name, l) - l <= bi)
                Pi = max(si - gi - lmax, 0); hi = gi + Pi; l = si - hi
                cells = {inf[y][3][name] for y in singles if inf[y][3][name] is not None}
                union = set().union(*[set(c[1]) for c in cells]) if cells else set()
                assert sum(len(c[1]) for c in cells) == len(union)                           # disjoint first failed cells
                favu = sum(1 for y in union if y % 3 == 2); unf = [y for y in union if y % 3 != 2]
                assert favu >= si - gi and len(unf) >= Lstar(name, favu) - favu and all(y in four for y in union)
                above = [y for y in unf if y > Zi]
                assert len(above) >= Pi and (i > 0 or Pi == 0)                                 # Lemma 24.1
                for c in cells:
                    wit = [y for y in c[1] if y in singles]
                    assert wit and all(yp > rho * y for yp in c[1] if yp % 3 != 2 and yp > Zi for y in wit)
                assert ui == e + rr + jj + l + hi and l >= 0                                   # Lemma 24.3, first line
                assert Lstar(name, l) - l <= bi and d >= 2 * rr + jj + Lstar(name, l) + hi
                k = e + rr + jj + l; Dq = 2 * rr + jj + Lstar(name, l); Phi = lambda v: A * v * v + B * v
                assert Phi(k + hi) <= TAU * Phi(e) + f * rr * rr + 512 * jj * jj + (Dq + hi) ** 2 + 8 * (k + hi) * hi     # Lemma 24.4
                U9 = Hp(9) + sum(Hp(p) for p in pis)
                assert Phi(ui) <= TAU * Phi(e) + f * Hp(2) ** 2 + 512 * U9 ** 2 + d * d + 8 * ui * hi
                sm = sums[name]; sm['Phi_u'] += Phi(ui); sm['Phi_e'] += Phi(e); sm['r2'] += Hp(2) ** 2; sm['j2'] += U9 ** 2; sm['d2'] += d * d; sm['uh'] += ui * hi
                tally['cases'] += 1; tally['deficit'] += Pi > 0
        for name in XI:
            A, B, f = COEF2[name]; sm = sums[name]
            assert sm['Phi_u'] <= TAU * sm['Phi_e'] + f * sm['r2'] + 512 * sm['j2'] + sm['d2'] + 8 * sm['uh']; tally['levels'] += 1
            if pop.survives(1):                                 # the even starting integers, halved, at the next cutoff
                Cn = defaultdict(int)
                for x in range(1, (X >> (i + 1)) + 1):
                    zz, bb = lab(x, t)
                    if zz > 2: Cn[(zz, bb)] += 1
                assert sm['Phi_e'] <= A * sum(v * v for v in Cn.values()) + B * sum(Cn.values()); tally['halved'] += 1

def sec24_populations():
    say("== Sections 24.1 and 24.2 on populations")
    tally = defaultdict(int)
    pops = [(t, cutoff_np(t)[0]) for t in range(10, 76)] + [(20, 630), (38, 4882), (30, 1000), (25, 2000), (14, 500)]
    for t, X in pops:
        pop = Levels(t, X)
        if not pop.C: continue
        for rho in (Fr(1), Fr(103, 100), Fr(104, 100), Fr(6, 5)): check_levels(pop, rho, tally)
        tally['pops'] += 1
    say(f"   on {tally['pops']} populations, four values of rho, the levels i = 0 to 3 and both tests ({tally['cases']} cases with a label): "
        f"u_i is the even starting integers plus the favorable images through Y_i; Lemma 24.1 (P_0 = 0; at least P_i unfavorable members above "
        f"Z_i in first failed cells, each beyond rho times its witness; P_i > 0 in {tally['deficit']} cases); Lemma 24.3, all four "
        f"relations; the inequality of Lemma 24.4 on these counts")
    say(f"   the comparison of one level before the norm estimates, summed over labels: {tally['levels']} cases (population, rho, level, test); "
        f"the sum over the halved even starting integers against the next cutoff in the {tally['halved']} cases where the marked integers survive one step")
    # the example
    pop = Levels(20, 630); lam = (20, 10); inf = pop.info(lam); Dl = pop.D(lam, pop.Y)
    assert pop.Y == 945 and T(315) == 473 and lab(315, 20) == lam and 473 in Dl and inf[473][0] == [0, 1, 0, 5, 1, 0, 2, 0, 1, 0] and inf[473][2]
    wd = {y: word(y, 19) for y in Dl}
    assert sorted(y for y in Dl if wd[y][:3] == wd[473][:3]) == [465, 473, 513] and [y % 3 == 2 for y in (465, 473, 513)] == [False, True, False]
    meet = lambda a, b: next(k for k in range(60) if lab(a, k) == lab(b, k))
    assert (meet(465, 473), meet(513, 473)) == (15, 19)
    X1 = 315; Y1 = (3 * X1 + 1) // 2; assert Y1 == 473 and int(Fr(103, 100) * Y1) == 487
    assert [y for y in Dl if y <= 473 and wd[y][:3] == wd[473][:3]] == [465, 473] and [y for y in Dl if y <= 473 and wd[y][:4] == wd[473][:4]] == [473]
    four = [y for y, (ee, J, single, fail) in inf.items() if J >= 2 and ee[0] < 2 and ee[1] < 2]
    assert [y for y in four if y % 3 != 2 and y <= 487] == [465]
    for name in XI:
        singles = [y for y in Dl if y <= 473 and y % 3 == 2 and inf[y][2]]; g1 = [y for y in singles if inf[y][3][name] is None]
        lmax = max(l for l in range(4) if Lstar(name, l) - l <= 1); assert (singles, g1, lmax) == ([473], [], 0) and inf[473][3][name][0] == 3
    assert cutoff_np(20)[0] == 63 and lab(20, 20)[0] == 1
    say("   the example t = 20, X = 630, label (20, 10): 473 = T(315) with runs (0, 1, 0, 5, 1, 0, 2, 0, 1, 0), the cell {465, 473, 513} "
        "at length three, first meetings at steps 15 and 19, Y_1 = 473, Z_1 = 487, only 465 in b_1, P_1 = 1 for both tests, the "
        "maximizing cutoff 63 and T^20(20) = 1: as stated")

# =========================================================================================================
# Lemma 24.4 and the constants of Theorem 24.2 and Corollary 24.6
# =========================================================================================================
def DJ(name, J, rho, zshift=64):
    A, B, f = COEF2[name]; w = Fr(1, 11585) + Fr(512, 262143); tot = 9 * Fr(5, 16) ** (J + 1)
    for i in range(J + 1):
        v = Fr(3, 2) + Fr(2 ** i, 2 ** 21); z = max(v + Fr(zshift * 2 ** i, 2 ** 20), (rho if i else 1) * v)
        tot += Fr(5, 16) ** i * (z ** 3 + v ** 3 * (Fr(f, 64) + 512 * w * w))
    return tot

def sec24_integer():
    say("== Lemma 24.4, Theorem 24.2 and Corollary 24.6")
    want = {"17/50": (21, 28336), "3/8": (13, 4550)}
    for name, q in XI.items():
        A, B, f = COEF2[name]; Phi = lambda v: A * v * v + B * v; assert A + B == 9
        Hinv = (1 - 2 * q) ** 2 / f + (1 - q) ** 2 / 512 + q * q; Hc = 1 / Hinv
        low = lambda m: (Hc - TAU * A / (TAU - 1)) * m * m - (TAU - 1) * B * B / (4 * A)
        m0, cnt0 = want[name]; assert low(m0) >= 0 > low(m0 - 1) and all(low(m) >= 0 for m in range(m0, 400))
        cnt = 0; mn = None
        for m in range(0, m0):
            assert m / (TAU - 1) - B / (2 * A) <= m
            for r in range(m + 1):
                for j in range(m - r + 1):
                    l = m - r - j; D = 2 * r + j + Lstar(name, l)
                    assert m <= (1 - 2 * q) * r + (1 - q) * j + q * D and f * r * r + 512 * j * j + D * D >= Hc * m * m
                    for e in range(m + 1):
                        slack = TAU * Phi(e) + f * r * r + 512 * j * j + D * D - Phi(e + m); cnt += 1; mn = slack if mn is None else min(mn, slack)
        assert (cnt, mn) == (cnt0, 0)
        direct = 0
        for k in range(0, 27):                                  # the full statement on a box, with g
            for e in range(k + 1):
                for r in range(k - e + 1):
                    for j in range(k - e - r + 1):
                        l = k - e - r - j; D = 2 * r + j + Lstar(name, l)
                        for g in (0, 1, 2, 3, 5, 9, 20):
                            assert Phi(k + g) <= TAU * Phi(e) + f * r * r + 512 * j * j + (D + g) ** 2 + 8 * (k + g) * g; direct += 1
                            extra = (2 * (A - 4) * k - 2 * D) * g - B * g * (g - 1)
                            assert Phi(k + g) - Phi(k) - ((D + g) ** 2 - D * D + 8 * (k + g) * g) == extra
                            if extra > 0: assert name == "17/50" and D < Fr(575, 1000) * k and 2 * e + j > Fr(1425, 1000) * k
        assert Lstar(name, 7) >= 14 and all(Lstar(name, l) >= 2 * l for l in range(300))
        if name == "17/50":
            assert 1 / (4 / (TAU * A) + Fr(1, 500)) * Fr(1425, 1000) ** 2 > A + 1 and Fr(5, 4) * Fr(1425, 1000) > Fr(178, 100) and 12 >= Fr(5, 4) * B
            assert all(Fr(115, 100) * k + (Fr(115, 100) * k) ** 2 / (4 * B) <= k * k + Fr(78, 100) * B * k for k in range(1, 2000))
        say(f"   Lemma 24.4, test {name}: the quadratic bound is nonnegative from m = {m0} on; the {cnt0} smaller cases have least slack 0: "
            f"as stated; the full inequality directly in {direct} cases with g up to 20")
    assert 11585 ** 2 < 2 ** 27 and Fr(1, 512) / (1 - Fr(1, 2 ** 18)) == Fr(512, 262143)
    d2 = DJ("17/50", 2, Fr(104, 100)); A, B, f = COEF2["17/50"]; S = lambda J: sum(TAU ** i for i in range(J + 1))
    assert d2 < Fr(5737883, 10 ** 6) and S(2) == Fr(39, 4) and (A + B / 4 + 1 - Fr(8, 10) - Fr(5737883, 10 ** 6)) / (8 * S(2)) > Fr(1838, 10 ** 6)
    table = {("17/50", 2): "5.693397", ("17/50", 3): "5.628602", ("17/50", 6): "5.600050", ("3/8", 2): "5.544669", ("3/8", 3): "5.476656", ("3/8", 6): "5.446685"}
    for (name, J), txt in table.items():
        val = DJ(name, J, Fr(103, 100)); assert Fr(txt) - Fr(1, 10 ** 6) <= val < Fr(txt), (name, J, float(val))
    low = lambda name, J, M, K: (COEF2[name][0] + COEF2[name][1] / M + 1 - K - Fr(table[(name, J)])) / (8 * S(J))
    assert Fr(259, 10 ** 6) < low("17/50", 3, 4, 1) < Fr(260, 10 ** 6) and Fr(2408, 10 ** 6) < low("17/50", 2, 4, Fr(8, 10)) < Fr(2409, 10 ** 6)
    assert Fr(623, 10 ** 6) < low("3/8", 2, 3, 1) < Fr(624, 10 ** 6)
    assert low("17/50", 6, Fr(431, 100), 1) > 0 > low("17/50", 6, Fr(432, 100), 1)
    say(f"   Theorem 24.2: D_2 at rho = 1.04 is {float(d2):.7f} < 5.737883, which gives 0.001838; the six values of D_J at rho = 1.03 are "
        f"each below the stated bound by less than 10^(-6); Corollary 24.6: 0.000259, 0.002408 and 0.000623 are the values rounded "
        f"down, and the bound at J = 6 is positive at M = 4.31 and negative at 4.32")

# =========================================================================================================
# Lemma 24.5
# =========================================================================================================
def Bal(x, k):
    """The balance B(x, k) of the proof of Lemma 24.5."""
    tot = Fr(0); v = x
    for _ in range(k):
        if v & 1: tot += Fr(1, v)
        v = T(v)
    return tot + Fr(7, x) - Fr(7, v)

class Grid:
    """The thresholds, the grid and the rounded updates of the paragraph "Counting prefixes", for a floor F and a bound U."""
    def __init__(self, F, U, na=32, nj=512, nth=128):
        self.F, self.U, self.na, self.nj, self.nth = F, U, na, nj, nth
        self.size = na * nj; self.OVER = self.size                              # the index of the overflow state
        self.val = [Fr(7 * (nj + j) * 2 ** a, nj) for a in range(na) for j in range(nj)]
        assert all(self.val[i] < self.val[i + 1] for i in range(self.size - 1))
        self.even = [None] * nj + list(range(self.size - nj))                   # V / 2: one binade down, or below 7
        self.odd = [self.round_up((g + 1) * (3 * F + 1) / (2 * F)) for g in self.val]
        self.start = [self.round_up((8 - Fr(i) * U / nth) * (3 * F + 1) / (2 * F)) for i in range(nth)]
        assert all(g / 2 == self.val[self.even[i]] for i, g in enumerate(self.val) if self.even[i] is not None) and all(g / 2 < 7 for g in self.val[:nj])
    def round_up(self, v):
        """The first grid point at least v (None below 7, the overflow index above the grid)."""
        if v < 7: return None
        a = 0
        while 7 * 2 ** (a + 1) <= v: a += 1
        j = -((-(v / (7 * 2 ** a) - 1) * self.nj).__floor__())                   # the ceiling
        if j == self.nj: a += 1; j = 0
        if a >= self.na: return self.OVER
        idx = a * self.nj + j; assert self.val[idx] >= v and (idx == 0 or self.val[idx - 1] < v)
        return idx
    def counts(self, rmax, wanted):
        """cnt_r(point): the number of words of length r along which the rounded value never falls below 7. Returns, for
        each wanted r, the sum over the thresholds of cnt_r at the point reached after the first odd update."""
        cnt = [1] * (self.size + 1); out = {}
        if 0 in wanted: out[0] = sum(cnt[p] for p in self.start)
        ev = [e if e is not None else -1 for e in self.even]; od = self.odd
        for r in range(1, rmax + 1):
            cnt.append(0)                                                       # index -1: a discarded threshold
            new = [cnt[ev[i]] + cnt[od[i]] for i in range(self.size)]; new.append(2 ** r); cnt = new
            if r in wanted: out[r] = sum(cnt[p] for p in self.start)
        return out
    def survivors(self, wd, vals=None):
        """For one parity word (first step odd): the number of thresholds that survive each prefix, by direct simulation."""
        res = []; state = [Fr(7) - Fr(i) * self.U / self.nth for i in range(self.nth)]; alive = [True] * self.nth; idx = [None] * self.nth
        for step, bit in enumerate(wd):
            for i in range(self.nth):
                if not alive[i]: continue
                if step == 0: nxt = self.start[i]
                elif idx[i] == self.OVER: nxt = self.OVER
                else: nxt = self.odd[idx[i]] if bit else self.even[idx[i]]
                if nxt is None: alive[i] = False
                idx[i] = nxt
            res.append(sum(alive))
        return res

def sec24_path():
    say("== Lemma 24.5")
    rng = random.Random(245); ident = 0
    for trial in range(300):                                    # the balance and the exact identity for V_k
        x = rng.randint(3, 10 ** 9); k = rng.randint(1, 40); s = Fr(rng.randint(0, 30), 7); k1 = rng.randint(0, k)
        assert Bal(x, k) == Bal(x, k1) + Bal(lab(x, k1)[0], k - k1)
        V = 7 - s; v = x
        for _ in range(k): V = (V + 1) * (3 + Fr(1, v)) / 2 if v & 1 else V / 2; v = T(v)
        assert V - 7 == v * (Bal(x, k) - s / x); ident += 1
        if x & 1: assert x * Bal(x, 1) == 8 - Fr(14 * x, 3 * x + 1) == Fr(10, 3) + Fr(14, 3 * (3 * x + 1))
        else: assert Bal(x, 1) < 0
    F = 2 ** 71; U = Fr(10, 3) + Fr(1, 10 ** 7); H = 640
    assert Fr(14, 3 * (3 * F + 1)) < Fr(1, 10 ** 7)
    # a small analogue: floor 16, length 10, every odd x coprime to three whose first inputs stay above the floor
    Fs, Hs = 16, 10; Us = Fr(10, 3) + Fr(14, 3 * (3 * Fs + 1)); gs = Grid(Fs, Us); small = 0; worst = Fr(0); dom = 0
    for x in range(Fs + 1, 2 ** Hs, 2):
        if x % 3 == 0 or any(lab(x, j)[0] < Fs for j in range(Hs)): continue
        mn = min(x * Bal(x, k) for k in range(1, Hs + 1)); surv = gs.survivors(word(x, Hs))
        assert all(a >= b for a, b in zip(surv, surv[1:])) and surv[0] == gs.nth
        fH = Us * surv[-1] / gs.nth; assert max(mn, 0) <= fH and mn < Us; small += 1; worst = max(worst, fH - max(mn, 0))
        exact = sum(1 for i in range(gs.nth) if all(x * Bal(x, k) > Fr(i) * Us / gs.nth for k in range(1, Hs + 1)))
        assert surv[-1] >= exact
        wdx = word(x, Hs)
        for i in range(0, gs.nth, 3):                          # the rounded value stays above the true one while the true one is above 7
            V = 7 - Fr(i) * Us / gs.nth; v = x; idx = None; alive_r = alive_t = True
            for step in range(Hs):
                V = (V + 1) * (3 + Fr(1, v)) / 2 if v & 1 else V / 2; v = T(v)
                if alive_r:
                    idx = gs.start[i] if step == 0 else (gs.OVER if idx == gs.OVER else (gs.odd[idx] if wdx[step] else gs.even[idx]))
                    alive_r = idx is not None
                alive_t = alive_t and V > 7
                if alive_t: assert alive_r and (idx == gs.OVER or gs.val[idx] >= V); dom += 1
    cs = gs.counts(Hs - 1, set(range(Hs)))                      # the mean over all words by the count of continuations
    for m in range(1, 9):
        brute = sum(gs.survivors((1,) + wd)[-1] for wd in itertools.product((0, 1), repeat=m - 1))
        assert brute == cs[m - 1]
    say(f"   the balance adds on concatenation and V_k - 7 = T^k x (B(x, k) - s / x) on {ident} random cases; with floor 16 and length "
        f"10, for each of the {small} odd x coprime to three whose inputs stay above the floor, the positive part of the least "
        f"x B(x, k) is at most f_H, and the rounded value dominates the true one at {dom} steps; the counts of continuations agree with a "
        f"direct simulation of every word up to length 8")
    # the decomposition on real paths, with a small floor
    Fp, Hp = 2 ** 8, 12; Up = Fr(10, 3) + Fr(14, 3 * (3 * Fp + 1)); paths = 0
    for trial in range(120):
        x = rng.randint(2 ** 14, 2 ** 40); path = [x]
        while T(path[-1]) >= Fp and len(path) < 400: path.append(T(path[-1]))
        if len(path) < 3 or len(set(path)) < len(path): continue
        short = path[:-1]; total = sum(Fr(1, v) for v in short if v & 1); i = 0; bound = exact = Fr(0); threes = 0; tail = 0
        while i < len(short):                                   # the final input is set aside; blocks from the beginning
            v = short[i]; left = len(short) - i
            if v & 1 and v < 2 ** Hp and v % 3 and left >= Hp:
                k = min(range(1, Hp + 1), key=lambda kk: Bal(v, kk)); exact += Bal(v, k); bound += max(Bal(v, k), 0); i += k
            else:
                exact += Bal(v, 1)
                if v & 1:
                    assert Bal(v, 1) < Up / v; bound += Up / v
                    if v % 3 == 0: threes += 1
                    elif v < 2 ** Hp: tail += 1
                else: assert Bal(v, 1) < 0
                i += 1
        assert i == len(short) and total == exact - Fr(7, short[0]) + Fr(7, path[-1]) and exact <= bound
        assert total <= bound + Fr(7, Fp) and threes <= 1 and tail <= Hp; paths += 1
    # the main computation
    g = Grid(F, U); need = {60} | set(range(70, H - 3)); sums = g.counts(H - 4, need)
    E = {m: U * sums[m - 1] / (128 * 2 ** m) for m in [61] + list(range(71, H - 2))}
    assert all(E[m] >= E[m + 1] for m in range(71, H - 3)) and E[61] >= E[71]
    ln2 = 2 * sum(Fr(1, 3 ** (2 * j + 1) * (2 * j + 1)) for j in range(8)) + Fr(2, 3 ** 17) / (17 * (1 - Fr(1, 9)))
    assert ln2 < Fr(693148, 10 ** 6) and float(ln2) > log(2)
    c = Fr(2, 3) * Fr(693148, 10 ** 6); main = (Fr(1, 2 ** 9) + 2 * c) * E[61] + c * sum(E[m] for m in range(71, H - 2))
    assert Fr(80690, 10 ** 6) < main < Fr(80691, 10 ** 6)             # the stated bound, and my value to six places
    # the reciprocal sums in one residue class, in a small analogue of the two prices
    recips = 0
    for trial in range(300):
        lam = Fr(rng.randint(1, 200), rng.choice((1, 1, 3, 8))); Zb = lam + rng.randint(4, 4000); sp = Fr(rng.randint(0, 99), 100); skip = rng.randint(0, 2)
        tot = 0.0; j = 0
        while lam + sp + j < Zb:
            if j % 3 != skip: tot += 1 / float(lam + sp + j)
            j += 1
        assert tot <= 2 / float(lam) + 2 / 3 * log(float(Zb / lam)) + 1e-12 and tot >= 2 / 3 * log(float(Zb / (lam + 3))) - 1e-12; recips += 1
    # higher inputs
    assert 1443 ** 3 > 3 * 1000 ** 3 and Fr(9772, 10 ** 4) ** 3 > (2 + sq_up(Fr(3))) / 4
    for h in range(1, 13):
        assert all(lab(x, h)[0] * 3 < 4 * 3 ** lab(x, h)[1] for x in range(1, 2 ** h))
        assert abs(sum(comb(h, J) * sqrt(4 / 3 * 3 ** J) for J in range(h + 1)) - sqrt(4 / 3) * (1 + sqrt(3)) ** h) < 1e-9 * 3 ** h
    high = 2 * U * (Fr(H + 2, 2 ** H) + Fr(1443, 1000) * Fr(9772, 10 ** 4) ** (H + 1) / (1 - Fr(9772, 10 ** 4)))
    exc = ((H + 1) * U + 8) / F; total = Fr(80691, 10 ** 6) + Fr(161, 10 ** 6) + exc
    assert high < Fr(161, 10 ** 6) and total < Fr(81, 1000) and 1 / (1 - Fr(81, 3000)) < Fr(1028, 1000)
    say(f"   the main computation (floor 2^71, 640 steps, 128 thresholds, a grid of 16384 points): E_61 = {float(E[61]):.6f}, "
        f"E_71 = {float(E[71]):.6f}, E_637 = {float(E[637]):.3e}; (2^-9 + 2c) E_61 + c (E_71 + ... + E_637) = {float(main):.7f} < 0.080691; "
        f"log 2 < 0.693148 by the stated series; the higher inputs cost {float(high):.7f} < 0.000161; the exceptions cost "
        f"{float(exc):.2e}; the total is below 0.081 and 1 / (1 - 0.027) < 1.028: as stated")
    say(f"   also: the decomposition into blocks on {paths} real paths above a floor of 256; the two prices of a reciprocal sum in "
        f"one residue class on {recips} small cases; T^h x < (4/3) 3^J for every x < 2^h up to h = 12; 3^(1/3) < 1.443 and the ratio below 0.9772")

# =========================================================================================================
# Sections 24.4 to 24.6
# =========================================================================================================
def cost(a, c, tau, f, rho, J, extra=0, shift=128):
    """sum_{i <= J} (tau/8)^i d_i^* + (A + b + extra) (tau/8)^(J+1), with z_i^(3/2) rounded up."""
    A = a + c; b = 10 - a; tot = (A + b + extra) * (tau / 8) ** (J + 1)
    for i in range(J + 1):
        v = Fr(3, 2) + Fr(2 ** i, 2 ** 21); z = max(v + Fr(shift * 2 ** i, 2 ** 20), (rho if i else 1) * v)
        tot += (tau / 8) ** i * ((sq_up(z ** 3) + Fr(1, 32768)) ** 2 + f * v ** 3 / 64 + c * rho ** 3)
    return tot

UNIT = {"17/50": (Fr(4737, 1000), Fr(62, 25), Fr(833, 100)), "3/8": (Fr(727, 200), Fr(219, 100), Fr(5))}

def unit_inequality(name, a, c, tau, f, nmax, ind, emax_extra=0):
    """The finite part of display (24.5): returns the number of cases and the least slack for g = 0 and n' < nmax."""
    q = XI[name]; A = a + c; b = 10 - a; Phi = lambda v: A * v * v + b * v; cnt = 0; mn = None
    for n1 in range(nmax):
        for r in range(n1 + 1):
            l = n1 - r; D = 2 * r + Lstar(name, l)
            for e in range(n1 + 1 + emax_extra):
                k = e + n1; slack = tau * Phi(e) + f * r * r + D * D + ind(k, e) - a * k * k - b * k
                cnt += 1; mn = slack if mn is None else min(mn, slack)
    return cnt, mn

def sec24_component():
    say("== Sections 24.4 to 24.6")
    # Theorem 24.7: the constants
    assert Fr(2 * 103, 300) == Fr(103, 150) and Fr(103, 150) ** 3 < Fr(726, 1274) ** 2
    S6 = sum(TAU ** i for i in range(7))
    gain = lambda name, M, D6: COEF2[name][0] + COEF2[name][1] / M + Fr(274, 1000) / M ** 2 - Fr(D6)
    assert gain("17/50", Fr(4375, 1000), "5.600050") > 0 and gain("3/8", Fr(3335, 1000), "5.446685") > 0 > gain("3/8", Fr(3336, 1000), "5.446685")
    lastok = max(k for k in range(4300, 4500) if gain("17/50", Fr(k, 1000), "5.600050") > 0)
    say(f"   Theorem 24.7: (1 - R) / (1 + R) > 0.274 at alpha = 103/150; with D_6 the bound is positive at M = 4.375 for 17/50 (it stays "
        f"positive up to {lastok / 1000}) and at M = 3.335 for 3/8 (negative at 3.336): as stated")
    # the ordinary cycle with first-entry labels: every x >= 3 enters at 2 through 4, and a label is a complete inverse list to 4
    entry = {}
    for x in range(3, 4001):
        h = next(k for k in range(1, 400) if lab(x, k)[0] <= 2); assert lab(x, h)[0] == 2 and lab(x, h - 1)[0] == 4
        entry[x] = (h, lab(x, h)[1])
    labels = defaultdict(list)
    for x, lb in entry.items(): labels[lb].append(x)
    nlab = 0
    for (h, J), mem in labels.items():
        if h <= 30: assert [y for y in complete_group(h - 1, 4, J) if y <= 4000] == mem; nlab += 1
    for x in range(3, 2000):
        for y in range(x + 2, min(x + 40, 2000), 2): assert (entry[x] == entry[y]) == (entry.get(T(x), (0, 0)) == entry.get(T(y), (0, 0))) or T(x) > 4000 or T(y) > 4000 or min(T(x), T(y)) < 3
    for X in (200, 1000, 3000):                                 # each target has one source; 1 - K is the weight of the labels that are no target
        u = defaultdict(int)
        for x in range(3, X + 1): u[entry[x]] += 1
        C = sum(v * v for v in u.values()); src = {lb for x, lb in entry.items() if x <= X and x & 1}
        targets = {(h - 1, J - 1) for (h, J) in src if (h - 1, J - 1) in u}
        assert sum(u[tg] ** 2 for tg in targets) + sum(v * v for lb, v in u.items() if lb not in targets) == C
        assert len(targets) == len({(h, J) for (h, J) in src if (h - 1, J - 1) in u})
    say(f"   the ordinary cycle as a model of first-entry labels: every x from 3 to 4000 enters at 2 through 4; each of {nlab} labels is "
        f"a complete inverse list to 4; within a fixed parity two integers have equal labels exactly when their images do; each "
        f"target has one source")
    # display (24.4) and the groups of its proof, on complete inverse lists whose members are within the ratio rho
    rng = random.Random(248); rho = Fr(103, 100); lists = cases = groups = assigned = 0; seen = defaultdict(int)
    for trial in range(300):
        n = rng.choice((10, 12, 14, 16, 18, 20, 22, 24)); a = rng.randint(2, 9); z = rng.randint(10 ** 9, 10 ** 10)
        G = complete_group(n, z, a)
        if len(G) < 2: continue
        assert max(G) * 100 < min(G) * 103; lists += 1
        full = list_info(G, n)
        # the groups: fixed runs after e_1 and fixed parities of e_0, e_1
        grp = defaultdict(list)
        for y in G:
            e = full[y][0]; grp[(e[0] % 2, e[1] % 2, tuple(e[2:]))].append(y)
        used = set()
        for key, mem in grp.items():
            mem.sort(); P = full[mem[0]][0][0] // 2 + full[mem[0]][0][1] // 2
            assert len(mem) == P + 1 and all(full[y][0][0] // 2 + full[y][0][1] // 2 == P for y in mem); groups += 1
            assert sum(1 for y in mem if y % 4 == 0) == P
        for y in G:
            e, J, single, fail = full[y]
            if y % 3 != 2 or single or e[0] >= 2 or e[1] >= 2: continue
            sidx = next(i for i in range(2, J + 1) if e[i] >= PI(i)); e2 = list(e); e2[sidx] -= PI(sidx); e2[0] += PI(sidx)
            tp = positions(e2); m0 = Fr(2 ** n * z, 3 ** J) - sum(Fr(2 ** tp[i - 1], 3 ** i) for i in range(1, J + 1))
            assert m0.denominator == 1 and int(m0) in full and int(m0) % 3 != 2; m0 = int(m0)
            key = (e2[0] % 2, e2[1] % 2, tuple(e2[2:])); mem = grp[key]
            assert mem[0] == m0 and len(mem) == 3 ** (sidx - 1) + 1 and mem[-1] < y and mem[-1] - m0 == 2 ** e[0] * (2 ** PI(sidx) - 1) // 3
            favs = sum(1 for v in mem if v % 3 == 2); Pg = len(mem) - 1
            assert favs + 1 <= Pg and 2 * (favs + 1) <= Pg + 1 and (Pg != 3 or favs == 1) and key not in used; used.add(key); assigned += 1
        for rep_ in range(6):
            top_case = rep_ % 2 == 0                            # the level i = 0 (the list is cut by Y) or a level i >= 1
            Yi = rng.choice(G) + rng.choice((0, 0, 1, 40, 200)); Y = Yi if top_case else 2 * max(G)
            orig = [y for y in G if y <= Y]; inf = list_info(orig, n)
            Vi = max(Yi + 128, min(Y, int(rho * Yi))); d = sum(1 for y in G if y <= Vi)
            fav = [y for y in orig if y % 3 == 2 and y <= Yi]
            r = sum(1 for y in fav if not inf[y][2]); Rm = sum(1 for y in orig if y <= Yi and y % 4 == 0); Fp = sum(1 for y in fav if y % 1024 == 0)
            for name in XI:
                g_ = sum(1 for y in fav if inf[y][2] and inf[y][3][name] is None); l = len(fav) - r - g_
                assert r <= Rm and d + Fp >= 2 * r + Lstar(name, l) + g_; cases += 1                    # display (24.4)
                seen['r'] += r > 0; seen['l'] += l > 0; seen['g'] += g_ > 0; seen['tight'] += d + Fp == 2 * r + Lstar(name, l) + g_; seen['big'] = max(seen['big'], len(G))
    say(f"   display (24.4) on {lists} complete inverse lists whose members lie within the ratio 1.03 (endpoints near 10^9 to 10^10), "
        f"{cases} cases (list, cutoff, test; the largest list has {seen['big']} members; r > 0 in {seen['r']} cases, failing singletons "
        f"in {seen['l']}, passing ones in {seen['g']}, equality in {seen['tight']}); in the same lists every group has P + 1 placements with P multiples of four "
        f"({groups} groups), and the {assigned} moves of pi_s even steps land on the least member of a group with P = 3^(s-1), below "
        f"the original, never twice in one group, with the stated span and counts")
    # display (24.5): the finite part and the step to g > 0
    want = {"17/50": (20, 2870), "3/8": (23, 4324)}; c = Fr(1, 8)
    ind1 = lambda k, e: 1 if (k == 1 and e == 0) else 0
    for name, q in XI.items():
        a, tau, f = UNIT[name]; A = a + c; b = 10 - a; d0 = tau * A - a; Hc = 1 / ((1 - 2 * q) ** 2 / f + q * q)
        lowq = lambda n1: (Hc - tau * A * a / d0) * n1 * n1 - tau * c * b / d0 * n1 - (tau - 1) ** 2 * b * b / (4 * d0)
        n0, cnt0 = want[name]; assert all(lowq(n1) >= 0 for n1 in range(n0, 500)) and d0 >= a
        cnt, mn = unit_inequality(name, a, c, tau, f, n0, ind1); assert (cnt, mn) == (cnt0, 0), (name, cnt, mn)
        Phi = lambda v: A * v * v + b * v; direct = 0
        for k0 in range(0, 26):
            for e in range(k0 + 1):
                for r in range(k0 - e + 1):
                    l = k0 - e - r; D = 2 * r + Lstar(name, l)
                    for g_ in (0, 1, 2, 3, 6, 15):
                        k = k0 + g_; assert a * k * k + b * k <= tau * Phi(e) + f * r * r + (D + g_) ** 2 + ind1(k, e) + 10 * k * g_; direct += 1
                        if g_: assert (2 * a - 10) * k0 * g_ + (a - 11) * g_ * g_ + b * g_ <= -g_
        say(f"   display (24.5), test {name}: the quadratic bound holds from n' = {n0} on (its value at n' = {n0 - 1} is {float(lowq(n0 - 1)):.3f}); "
            f"the {cnt0} smaller cases have least slack 0: as stated; the full inequality directly in {direct} cases with g up to 15")
    # the totals and the table of Theorem 24.8
    tot = {name: cost(UNIT[name][0], c, UNIT[name][1], UNIT[name][2], rho, 6) for name in XI}
    assert tot["17/50"] < Fr(5868583, 10 ** 6) and tot["3/8"] < Fr(5317767, 10 ** 6)
    def lower(name, M, J, rho_, mult=11, extra=0, coef=None):
        a, tau, f = coef or UNIT[name]; cc = c if coef is None else Fr(1, 4)
        return (a + cc + (10 - a) / Fr(M) - cost(a, cc, tau, f, rho_, J, extra)) / (mult * sum(tau ** i for i in range(J + 1)))
    rows = [("17/50", "4", 2, "0.001819"), ("17/50", "5", 4, "0.0000519"), ("17/50", "5.22", 6, "0.00000038"),
            ("3/8", "3", 1, "0.00648"), ("3/8", "4", 4, "0.0000593"), ("3/8", "4.08", 6, "0.000001")]
    shown = []
    for name, M, J, txt in rows:
        val = lower(name, Fr(M), J, rho); unit = Fr(1, 10 ** len(txt.split(".")[1]))
        assert Fr(txt) < val < Fr(txt) + unit, (name, M, J, float(val)); shown.append(f"{float(val):.4e}")    # strict, and rounded down
    say(f"   Theorem 24.8: the total costs at J = 6 are {float(tot['17/50']):.7f} < 5.868583 and {float(tot['3/8']):.7f} < 5.317767; the six "
        f"lower bounds of the table are strict and are the values rounded down; computed values: " + ", ".join(shown))
    # Lemma 24.9 and display (24.6): the case analysis on complete inverse lists (any endpoint; the ordinary cycle has endpoint 4)
    small2 = small3 = pass3 = four3 = cyc = pair3 = 0
    for z in range(1, 601):
        for n in range(1, 17):
            for J in range(0, min(n, 7) + 1):
                G = complete_group(n, z, J)
                if not G or len(G) > 3: continue
                if len(G) == 3 and any(y % 8 == 4 and y + 1 in G for y in G): pair3 += 1; assert sum(1 for y in G if y % 2 == 0) == 2
                inf = list_info(G, n); cyc += z == 4
                def passing_singleton(y):
                    e, Jy, single, fail = inf[y]
                    return single and all(v is None for v in fail.values())      # with fewer than two odd steps nothing is tested
                if len(G) <= 2 and G[0] & 1:
                    assert all(y % 4 for y in G) and all(passing_singleton(y) for y in G if y % 3 == 2); small2 += 1
                if len(G) == 3 and sum(1 for y in G if y % 2 == 0) == 1:
                    small3 += 1; ev = next(y for y in G if y % 2 == 0)
                    for y in G:
                        if y % 3 != 2: continue
                        if inf[y][2]: assert passing_singleton(y); pass3 += 1
                        else: assert ev % 4 == 0 and complete_group(n - 1, z, J) == [ev // 2]; four3 += 1
    assert complete_group(3, 17, 1) == [44, 45] and 44 % 3 == 2 and runs(word(44, 3))[0] == 2 and 45 * 100 < 103 * 44
    say(f"   Lemma 24.9, the case of a small complete label, on complete inverse lists to every endpoint up to 600 and length up to 16 "
        f"({cyc} of them to the endpoint 4 of the ordinary cycle): {small2} lists with at most two members and an odd minimum have no "
        f"multiple of four, and each favorable member is a singleton that passes both tests; display (24.6): among {small3} lists "
        f"with three members, one of them even, a favorable singleton passes ({pass3} times) and otherwise the even member is a "
        f"multiple of four whose half is alone in its list ({four3} times: this second case never occurred; the {pair3} lists of "
        f"three members that contain a pair 4u, 4u + 1 with u odd all have two even members); the list {{44, 45}} to 17: as stated")
    # Corollary 24.10
    a, cc, tau, f = Fr(9, 2), Fr(1, 4), Fr(234, 100), Fr(628, 100); gam = Fr(7, 4); A = a + cc; b = 10 - a; q = XI["17/50"]
    assert (A, b) == (Fr(19, 4), Fr(11, 2)) and gam <= tau and 10 + gam < 12
    ind3 = lambda k, e: (1 if (k == 1 and e == 0) else 0) + (gam if (k == 3 and e == 1) else 0) - (1 if (k == 1 and e == 1) else 0)
    d0 = tau * A - a; Hc = 1 / ((1 - 2 * q) ** 2 / f + q * q)
    lowq = lambda n1: (Hc - tau * A * a / d0) * n1 * n1 - tau * cc * b / d0 * n1 - (tau - 1) ** 2 * b * b / (4 * d0)
    assert all(lowq(n1) >= 0 for n1 in range(29, 600)) and d0 >= a
    cnt, mn = unit_inequality("17/50", a, cc, tau, f, 29, ind3, emax_extra=1); assert (cnt, mn) == (8990, 0), (cnt, mn)
    Phi = lambda v: A * v * v + b * v
    slack = lambda e, r, l, ff: tau * Phi(e) + ff * r * r + (2 * r + Lstar("17/50", l)) ** 2 + ind3(e + r + l, e) - a * (e + r + l) ** 2 - b * (e + r + l)
    assert slack(18, 10, 17, Fr(627, 100)) == Fr(-2, 25) and slack(18, 10, 17, f) == Fr(-2, 25) + 1
    direct = 0
    for k0 in range(0, 30):
        for e in range(k0 + 1):
            for r in range(k0 - e + 1):
                l = k0 - e - r; D = 2 * r + Lstar("17/50", l)
                for g_ in (0, 1, 2, 4, 9):
                    k = k0 + g_; assert a * k * k + b * k <= tau * Phi(e) + f * r * r + (D + g_) ** 2 + ind3(k, e) + 10 * k * g_; direct += 1
                    if g_: assert (2 * a - 10) * k0 * g_ + (a - 11) * g_ * g_ + b * g_ <= -(k0 + 1) * g_
    r28 = Fr(1028, 1000); t17 = cost(a, cc, tau, f, r28, 6, extra=1); t38 = cost(UNIT["3/8"][0], c, UNIT["3/8"][1], UNIT["3/8"][2], r28, 6)
    assert t17 < Fr(5744751, 10 ** 6) and t38 < Fr(5308594, 10 ** 6)
    rows = [("17/50", "4", 2, "0.00236"), ("17/50", "5", 3, "0.000262"), ("17/50", "5.5", 5, "0.000002")]; shown = []
    for name, M, J, txt in rows:
        val = lower(name, Fr(M), J, r28, mult=12, extra=1, coef=(a, tau, f)); unit = Fr(1, 10 ** len(txt.split(".")[1]))
        assert Fr(txt) < val < Fr(txt) + unit, (M, J, float(val)); shown.append(f"{float(val):.4e}")
    val = lower("3/8", Fr("4.11"), 6, r28); assert Fr(3, 10 ** 8) < val < Fr(4, 10 ** 8); shown.append(f"{float(val):.4e}")
    say(f"   Corollary 24.10: the quadratic bound holds from n' = 29 on (value {float(lowq(28)):.3f} at 28); the 8990 smaller cases have "
        f"least slack 0; with f = 6.27 the case (18, 10, 17, 0) fails by 2/25; the full inequality directly in {direct} cases; the total "
        f"costs at J = 6 are {float(t17):.7f} < 5.744751 and {float(t38):.7f} < 5.308594; the four lower bounds of the table are strict and are the values rounded down; "
        f"computed values: " + ", ".join(shown))

if __name__ == "__main__":
    sec24_populations()
    sec24_integer()
    sec24_path()
    sec24_component()
    say("all checks passed")
