#!/usr/bin/env python3
"""Section 25 of "Synchronized pairs in the Collatz map" (version 1.0, review candidate 3):
an independent check of the statements and of every number quoted there.

Usage: python3 sec25_check.py      (uses sec5_11_check.py, sec17_20_check.py, sec21_23_check.py and sec24_check.py beside it)

Written from the text of the paper alone. The paper's own programs were not read.
"""
import sys, random, itertools
from collections import defaultdict
from fractions import Fraction as Fr
from math import isqrt, sqrt, log, ceil
import numpy as np
import mpmath as mp
from sec5_11_check import cutoff_np
from sec17_20_check import T, lab, word, runs, W as Wrun, complete_group
from sec21_23_check import list_info, XI, Lstar, passes
from sec24_check import Levels, sq_up, PI

mp.mp.dps = 40
def say(*a): print(" ".join(str(x) for x in a), flush=True)
def trunc(x, digits): return int(mp.floor(mp.mpf(x) * 10 ** digits))        # the first digits of a positive number
def bl(v): return int(v).bit_length()
RHO = Fr(1028, 1000)

def steps(x, n):
    """(T^i x, J_i, q_i, A_i) for 0 <= i <= n, with q_i = 2^i / 3^J_i and A_i = q_i T^i x - x."""
    out = []; y = x; J = 0
    for i in range(n + 1):
        q = Fr(2 ** i, 3 ** J); out.append((y, J, q, q * y - x)); J += y & 1; y = T(y)
    return out

class Pop:
    """The marked starting integers through Umax at the deadline t, and C(U) for every U at once."""
    def __init__(self, t, Umax):
        self.t, self.Umax = t, Umax
        v = np.arange(Umax + 1, dtype=np.int64); j = np.zeros(Umax + 1, dtype=np.int64)
        for _ in range(t):
            odd = (v & 1) == 1; v = np.where(odd, (3 * v + 1) >> 1, v >> 1); j += odd
        self.z, self.j = v, j; self.marked = v > 2; self.key = v * 512 + j
        idx = np.flatnonzero(self.marked); ks = self.key[idx]; order = np.argsort(ks, kind='stable'); sk = ks[order]; m = len(sk)
        start = np.r_[True, sk[1:] != sk[:-1]]; first = np.maximum.accumulate(np.where(start, np.arange(m), 0))
        rank = np.empty(m, dtype=np.int64); rank[order] = np.arange(m) - first
        inc = np.zeros(Umax + 1, dtype=np.int64); inc[idx] = 2 * rank + 1; self.cum = np.cumsum(inc)
    def C(self, U):
        U = int(U); assert U <= self.Umax, (U, self.Umax); return int(self.cum[U]) if U >= 1 else 0
    def arrivals(self, n):
        """for every starting integer: does its value at the deadline enter {1, 2} within the next n steps"""
        zz = self.z.copy(); hit = np.zeros(len(zz), dtype=bool)
        for _ in range(n):
            odd = (zz & 1) == 1; zz = np.where(odd, (3 * zz + 1) >> 1, zz >> 1); hit |= zz <= 2
        return hit

# =========================================================================================================
# Section 25.1: display (25.1), the figure, Proposition 25.1
# =========================================================================================================
def crossing_data(x, n, Q, Wc):
    """first time i <= n with q_i >= Q and whether A_i < W then; first time h <= n with A_h >= W (None if none)"""
    y = x; J = 0; iQ = None; below = None; h = None
    for i in range(0, n + 1):
        p2, p3 = 2 ** i, 3 ** J; num = p2 * y - p3 * x                       # A_i = num / 3^J
        if h is None and num >= Wc * p3: h = i
        if iQ is None and i >= 1 and p2 * Q.denominator >= Q.numerator * p3: iQ = i; below = num < Wc * p3
        J += y & 1; y = T(y)
    return iQ, below, h

def window_max(chosen, Wc):
    """the largest number of chosen integers in an interval (a - W, a], for an integer W"""
    top = max(chosen) + Wc + 1; cnt = [0] * (top + 1)
    for x in chosen: cnt[x] = 1
    cum = list(itertools.accumulate(cnt)); return max(cum[a] - cum[a - Wc] for a in range(Wc, top + 1))

def prop251_primitive(t, V, n, Q, Wc, odd_only, tally):
    """The steps of the proof of Proposition 25.1 at an arbitrary cutoff V, with C((V + W) / q) in place of the cubic bound."""
    r = Fr(4 * Wc - 1, 3 * n); Umax = int((V + Wc) / min(r, Q, Fr(1, 4))) + 2
    pop = Pop(t, Umax); arr = pop.arrivals(n)
    chosen = [x for x in range(1, V + 1) if pop.marked[x] and not arr[x] and (x % 2 == 1 or not odd_only)]
    if not chosen: return
    H = window_max(chosen, Wc); assert H <= (ceil(Wc / 2) if odd_only else Wc)
    lQ = defaultdict(int); lc = defaultdict(int); lall = defaultdict(int); per = defaultdict(lambda: defaultdict(int)); qstar = {}
    for x in chosen:
        key = int(pop.key[x]); iQ, below, h = crossing_data(x, n, Q, Wc)
        if iQ is not None and below: lQ[key] += 1
        if h is not None: lc[key] += 1
        if iQ is not None or h is not None: lall[key] += 1
        for (y, J, q, A) in steps(x, n):                                         # the count vectors at a fixed time and odd count
            if A < Wc:
                i = bl(q.numerator) - 1; per[(i, J)][key] += 1
                assert q * y - Wc < x <= q * y and y <= (V + Wc) / q
                dkey = int(pop.key[y]) if y <= Umax else None
                if dkey is not None:
                    assert pop.marked[y]                                            # the destination is marked, outside arrivals
                    zz, jj = lab(x, t); z2, j2 = lab(zz, i)
                    assert lab(y, t) == (z2, jj + j2 - J)                           # one source label, one destination label
        if iQ is not None and below:
            sx = steps(x, iQ); q = sx[iQ][2]; assert Q <= q < 2 * Q and sx[iQ - 1][0] % 2 == 0                         # the crossing follows an even input
            assert qstar.setdefault(iQ, q) == q                                     # at most one odd count per time
    norm = lambda d: sqrt(sum(v * v for v in d.values()))
    for (i, J), vec in per.items():
        q = Fr(2 ** i, 3 ** J)
        if (V + Wc) / q <= Umax:
            assert sum(v * v for v in vec.values()) <= H * H * pop.C((V + Wc) / q); tally['fixed'] += 1
    bQ = H * sum(sqrt(pop.C((V + Wc) / q)) for q in qstar.values())
    bc = H * 3 / (2 * (4 * Wc - 1)) * sum(float(q - r) * sqrt(pop.C((V + Wc) / q))
                                           for i in range(n) for q in (Fr(2 ** i, 3 ** b) for b in range(i + 1)) if q > r)
    assert norm(lQ) <= bQ * (1 + 1e-12) and norm(lc) <= bc * (1 + 1e-12) and norm(lall) <= (bQ + bc) * (1 + 1e-12)
    tally['prim'] += 1; tally['removed'] += sum(lall.values()); tally['chosen'] += len(chosen)
    if norm(lall) > 0: tally['tight'] = max(tally['tight'], norm(lall) / (bQ + bc))

def prop251_peak(t, tally):
    """Display (25.2) as stated, at the true maximum of the deadline t."""
    X, C = cutoff_np(t)
    for V in (X, 2 * X, max(1, X // 2)):
        for n in (1, 3, 6):
            pop = Pop(t, V + 1); arr = pop.arrivals(n); assert V != X or pop.C(X) == C
            En = sum(v * v for v in np.unique(pop.key[1:V + 1][pop.marked[1:V + 1] & arr[1:V + 1]], return_counts=True)[1].tolist())
            u = defaultdict(int)
            for x in range(1, V + 1):
                if pop.marked[x]: u[int(pop.key[x])] += 1
            for odd_only in (False, True):
                chosen = [x for x in range(1, V + 1) if pop.marked[x] and not arr[x] and (x % 2 == 1 or not odd_only)]
                for Wc in (1, 2, 5):
                    H = ceil(Wc / 2) if odd_only else Wc
                    for Q in (Fr(3, 2), Fr(2), Fr(4)):
                        l = defaultdict(int); lc = defaultdict(int)
                        for x in chosen:
                            iQ, below, h = crossing_data(x, n, Q, Wc)
                            if iQ is not None or h is not None: l[int(pop.key[x])] += 1
                            if h is not None: lc[int(pop.key[x])] += 1
                        base = H * ((V + Wc) / X) ** 1.5; second = 3.271 * (n / (4 * Wc - 1)) ** 1.5
                        rhs = base * (n * float(Q) ** -1.5 + second)
                        assert sqrt(sum(v * v for v in l.values()) / C) <= rhs and sqrt(sum(v * v for v in lc.values()) / C) <= base * second
                        touching = sum(2 * u[k] * v - v * v for k, v in l.items())     # ordered pairs with a removed member
                        assert touching / C <= 2 * (V / X) ** 1.5 * rhs and (touching + En) / C <= En / C + 2 * (V / X) ** 1.5 * rhs
                        if V == X:                                                    # the loss in m, by Cauchy's inequality
                            p = sum(u[k] ** 2 for k in {int(pop.key[x]) for x in chosen}) / C
                            assert sum(u[k] * v for k, v in l.items()) / C <= sqrt(p) * rhs * (1 + 1e-12)
                        tally['peak'] += 1

def sec251():
    # display (25.1) and the two rules for one step
    n = 0
    for x in range(1, 1201):
        st = steps(x, 45); tot = Fr(0)
        for i, (y, J, q, A) in enumerate(st):
            assert tot == 4 * A + q - 1 and A >= 0; tot += q; n += 1
            if i < 45:
                y2, J2, q2, A2 = st[i + 1]
                assert (q2, A2) == ((2 * q / 3, A + q / 3) if y % 2 else (2 * q, A))
    st = steps(12, 5); qs = [s[2] for s in st]; assert qs == [1, 2, 4, Fr(8, 3), Fr(16, 9), Fr(32, 9)]
    cross = [i for i in range(1, 6) if qs[i] >= 3 and qs[i - 1] < 3]; assert cross == [2, 5]
    say(f"25.1  display (25.1) holds exactly in {n} cases (x up to 1200, 45 steps). The figure: Q_i(12) = 1, 2, 4, 8/3, 16/9, 32/9; "
        f"crossings of 3 at times {cross}")
    # the constant of Proposition 25.1
    s3 = mp.sqrt(3); al = 1 / (1 - 1 / s3); be = 1 / (1 - 1 / (3 * s3)); astar = 3 * be / al
    f = lambda a: al / mp.sqrt(a) - be / a ** mp.mpf(1.5); B = f(astar)
    assert astar >= 1 and all(f(1 + mp.mpf(k) / 200) <= B for k in range(0, 20000)) and abs(mp.diff(f, astar)) < mp.mpf(10) ** -30
    coef = 3 * s3 * B / 2; assert coef < mp.mpf('3.271')
    s_hi = Fr(57735027, 10 ** 8); assert 3 * s_hi ** 2 > 1 and (Fr(4, 3) + s_hi) / (1 - s_hi) ** 2 < Fr(3271, 1000) ** 2   # exact
    assert abs(coef ** 2 - (mp.mpf(4) / 3 + 1 / s3) / (1 - 1 / s3) ** 2) < mp.mpf(10) ** -30
    worst = 0
    for i in range(0, 26):
        qs = [mp.mpf(2) ** i / mp.mpf(3) ** b for b in range(i + 1)]
        for k in range(-40, 60):
            r = mp.mpf('1.19') ** k * mp.mpf('0.731')
            lhs = sum((q - r) / q ** mp.mpf(1.5) for q in qs if q > r); assert lhs <= B / mp.sqrt(r)
            worst = max(worst, lhs * mp.sqrt(r) / B)
    say(f"25.1  the maximum is at a = {mp.nstr(astar, 8)}, B = {mp.nstr(B, 8)}, 3 sqrt(3) B / 2 = {mp.nstr(coef, 8)} < 3.271; "
        f"the series bound on 2600 pairs (time, r), largest ratio to B / sqrt(r) {mp.nstr(worst, 6)}")
    # the numerical example
    X = mp.mpf(2) ** 71; nn = 64; Q = mp.mpf(2) ** 28; Wc = mp.mpf(2) ** 30
    here = 2 * Wc * ((X + Wc) / X) ** mp.mpf(1.5) * (nn * Q ** mp.mpf(-1.5) + mp.mpf('3.271') * (nn / (4 * Wc - 1)) ** mp.mpf(1.5))
    there = 2 * sum((1 + i * Q) * ((X / Q + mp.mpf(i) / 3) / X) ** mp.mpf(1.5) for i in range(1, nn + 1))
    assert mp.mpf('0.0440') < here < mp.mpf('0.0441') and mp.mpf('0.2539') < there < mp.mpf('0.2540') and Wc == Q * 4 and nn ** (1 / 3) > 3.9999
    say(f"25.1  the example (X = 2^71, n = 64, Q = 2^28, W = 2^30): {mp.nstr(here, 6)} < 0.0441 here and {mp.nstr(there, 6)} > 0.2539 "
        f"in (8.1); here the ratio to 2 n^(4/3) / sqrt(Q) is {mp.nstr(here / (2 * nn ** (mp.mpf(4) / 3) / mp.sqrt(Q)), 5)}")
    # the steps of the proof on real populations, at arbitrary cutoffs and at true maxima
    tally = defaultdict(float)
    for t in (9, 20, 33):
        for (V, n, Q, Wc) in ((3000, 4, Fr(4), 8), (3000, 8, Fr(8), 16), (3000, 12, Fr(3, 2), 12), (4096, 10, Fr(16), 64),
                              (2500, 6, Fr(2), 3), (4096, 16, Fr(40), 200)):
            for odd_only in (False, True): prop251_primitive(t, V, n, Q, Wc, odd_only, tally)
    for t in (10, 12, 14, 16, 18, 20, 23, 26): prop251_peak(t, tally)
    say(f"25.1  the proof of Proposition 25.1 step by step on {int(tally['prim'])} real populations at fixed cutoffs "
        f"({int(tally['fixed'])} count vectors at a fixed time and odd count; {int(tally['removed'])} of {int(tally['chosen'])} chosen "
        f"integers removed; the removed norm reaches {tally['tight']:.3f} of its bound); display (25.2) as stated, with both "
        f"orientations and the loss in m, in {int(tally['peak'])} cases at true maxima")

# =========================================================================================================
# Section 25.2: the weights, Theorem 25.2, the finite version, display (25.4)
# =========================================================================================================
def wb(b): k = bl(b) - 1; return 2 ** k * (k + 1) * (k + 2)

def time_of(b, L, entry):
    """the least i with 8^i / c_i >= 27^b L^3 w_b"""
    i = 1
    while Fr(8 ** i, (i + 1) if entry else 1) < 27 ** b * L ** 3 * wb(b): i += 1
    return i

def first_multiplier(x, L, entry, horizon):
    """the first time i >= 1 with q_i^3 >= L^3 w_b c_i (b = J_i(x) >= 1), with (i, b, T^i x, q_i); None within the horizon"""
    y = x; J = 0
    for i in range(0, horizon + 1):
        if i >= 1 and J >= 1 and Fr(8 ** i, 27 ** J) >= L ** 3 * wb(J) * ((i + 1) if entry else 1): return i, J, y, Fr(2 ** i, 3 ** J)
        J += y & 1; y = T(y)
    return None

def first_hit(x, L, entry, horizon):
    """the first time i >= 1 with T^i x <= x / (L (w_b c_i)^(1/3))"""
    y = x; J = 0
    for i in range(0, horizon + 1):
        if i >= 1 and J >= 1 and Fr(y) ** 3 * L ** 3 * wb(J) * ((i + 1) if entry else 1) <= x ** 3: return i, J, y
        J += y & 1; y = T(y)
    return None

def entry_model(Tm, cyc, top, pad):
    """first-entry labels (cycle vertex, time, odd count) for 1..top under the map Tm, and the two directions of the label map"""
    info = {}
    for x in range(1, top + 1):
        path = [(x, 0)]; y = x; J = 0; tau = None
        for i in range(0, 4000):
            if tau is None and y in cyc: tau = i; ent = (y, i, J)
            if tau is not None and i >= tau + pad: break
            J += y & 1; y = Tm(y); path.append((y, J))
        assert tau is not None; info[x] = (ent, path)
    label = lambda v: info[v][0] if v in info else None
    fwd = defaultdict(set); back = defaultdict(set); back_entry = defaultdict(set)
    for x in range(1, top + 1):
        ent, path = info[x]
        for i in range(1, len(path)):
            y, b = path[i]; mu = label(y)
            if mu is None: continue                                                # a destination above the range studied
            fwd[(ent, i, b)].add(mu); back[(mu, i, b)].add(ent)
            if i <= ent[1]: back_entry[(mu, i, b)].add(ent)
            if i <= ent[1]: assert mu == (ent[0], ent[1] - i, ent[2] - b)            # subtract i, b from the entry clocks
            else: assert mu == (y, 0, 0)                                            # after entry: the vertex itself
    assert all(len(v) == 1 for v in fwd.values()) and all(len(v) == 1 for v in back_entry.values())
    worst = 0; example = None
    for (mu, i, b), src in back.items():
        if mu[1] > 0: assert len(src) == 1                                          # off the cycle: one source label
        else:
            assert len(src) <= i + 1 and len({e[1] for e in src}) == len(src)      # one source label for each entry time
            if len(src) > worst: worst = len(src); example = (mu, i, b, sorted(src))
    return len(fwd), len(back), worst, example, info, back

def finite_version(t, X, n, L, tally):
    """The finite form of Theorem 25.2 at a fixed cutoff: labels at t + n, mergers and arrivals."""
    pop = Pop(t, X); arr = pop.arrivals(n)
    surv = [x for x in range(1, X + 1) if pop.marked[x] and not arr[x]]
    late = {x: lab(x, t + n) for x in surv}; orig = {x: int(pop.key[x]) for x in surv}
    hits = {}
    for x in surv:
        if x % 2:
            fm = first_multiplier(x, L, False, n)
            if fm is not None: hits[x] = fm
    dest = {}                                                                      # (i, b, destination label at t) -> source label at t + n
    for x, (i, b, y, q) in hits.items():
        assert time_of(b, L, False) == i and steps(x, i)[i - 1][0] % 2 == 0         # the odd count fixes the time; the last input is even
        assert lab(y, t)[0] > 2                                                     # the destination is marked
        assert dest.setdefault((i, b, lab(y, t)), late[x]) == late[x]
    n_orig = len({orig[x] for x in hits}); n_late = len({late[x] for x in hits})
    c_orig = defaultdict(int); c_late = defaultdict(int)
    for x in surv: c_orig[orig[x]] += 1; c_late[late[x]] += 1
    delta = sum(v * v for v in c_late.values()) - sum(v * v for v in c_orig.values())
    assert delta >= 0 and len(c_orig) - len(c_late) <= delta / 2                   # merging k labels adds at least 2 (k - 1) squares
    assert n_late <= len(dest) and n_orig <= n_late + delta / 2
    rho_star = max((q * y / x for x, (i, b, y, q) in hits.items()), default=Fr(1))
    by_b = defaultdict(set)
    for (i, b, mu) in dest: by_b[(i, b)].add(mu)
    big = Pop(t, int(rho_star * X) + 2)
    assert all(len(v) <= big.C(rho_star * X / Fr(2 ** i, 3 ** b)) for (i, b), v in by_b.items())
    tally['fin'] += 1; tally['hits'] += len(hits); tally['orig'] += n_orig; tally['late'] += n_late; tally['delta'] += delta

def sec252():
    for K in range(1, 13):
        assert sum(Fr(1, wb(b)) for b in range(1, 2 ** K)) == 1 - Fr(1, K + 1)
    assert all(wb(b) <= wb(b + 1) for b in range(1, 5000)) and [wb(b) for b in (1, 2, 3, 4, 7, 8)] == [2, 12, 12, 48, 48, 160]
    say("25.2  the weights w_b: the sum over b < 2^K of 1 / w_b is 1 - 1/(K+1) for K up to 12, so the full sum is 1; nondecreasing")
    # the steps of the proof of Theorem 25.2 on real trajectories
    cases = hitsn = 0
    for L in (Fr(11, 10), Fr(3, 2), Fr(2), Fr(4), Fr(12)):
        for entry in (False, True):
            for x in range(3, 6001, 2):
                fm = first_multiplier(x, L, entry, 400); fh = first_hit(x, L, entry, 400)
                if fh is not None:
                    i, b, y = fh; st = steps(x, i); vals = [s[0] for s in st]
                    assert len(set(vals)) == len(vals) and st[i][2] ** 3 >= L ** 3 * wb(b) * ((i + 1) if entry else 1)   # distinct inputs; the multiplier
                    assert fm is not None and fm[0] <= i; hitsn += 1
                if fm is not None:
                    i, b, y, q = fm; st = steps(x, i)
                    assert st[i - 1][0] % 2 == 0 and i == time_of(b, L, entry) and i >= 2 and b >= 1; cases += 1
    say(f"25.2  on the odd integers below 6000, five values of L and both choices of c_i: {hitsn} first drops, each after distinct inputs "
        f"and with the multiplier condition; {cases} first multiplier crossings, each after an even input and at the time fixed by its odd count")
    # the two directions of the label map, on models with first-entry labels
    a1 = entry_model(T, {1, 2}, 3000, 12); info = a1[4]
    assert info[13][0] == (2, 6, 2) and info[17][0] == (2, 8, 3) and lab(13, 8) == (2, 3) == lab(17, 8)
    assert {(2, 6, 2), (2, 8, 3)} <= a1[5][((2, 0, 0), 8, 3)]                   # two source labels, one destination, same time and odd count
    Tm = lambda v: v // 2 if v % 2 == 0 else (3 * v - 1) // 2
    c3 = [5, 7, 10]; c11 = [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]
    assert Tm(1) == 1 and all(Tm(c[k]) == c[(k + 1) % len(c)] for c in (c3, c11) for k in range(len(c)))
    a2 = entry_model(Tm, {1} | set(c3) | set(c11), 3000, 24)
    say(f"25.2  first-entry labels on the ordinary cycle (integers to 3000, 12 steps past entry): {a1[0]} triples (source label, time, "
        f"odd count), each with one destination label; {a1[1]} triples (destination label, time, odd count): one source label if the "
        f"destination is off the cycle or the time is at most the entry time, and at most {a1[2]} otherwise")
    say(f"25.2  13 and 17: first-entry labels (2,6,2) and (2,8,3), both with label (2,3) at time eight, as stated. The same test on the "
        f"three cycles of the map with 3x-1 (lengths 1, 3, 11; 24 steps past entry): {a2[0]} and {a2[1]} triples, up to {a2[2]} source "
        f"labels for one destination on a cycle, one for each entry time and never more than the time plus one, for instance "
        f"{a2[3][3][:3]} to {a2[3][0]} at time {a2[3][1]}")
    # the label map at a common deadline, also for times beyond the deadline
    n = 0
    for t in (5, 9):
        for x in range(1, 1500):
            z, j = lab(x, t)
            for i in range(1, 15):
                y, b = lab(x, i); zi, ji = lab(z, i)
                assert lab(y, t) == (zi, j + ji - b); n += 1
    tally = defaultdict(int)
    for (t, X) in ((12, 3000), (20, 3000), (31, 2500)):
        for n2 in (6, 12):
            for L in (Fr(11, 10), Fr(13, 10), Fr(2)): finite_version(t, X, n2, L, tally)
    say(f"25.2  at a common deadline the destination label is (T^i z, j + J_i(z) - b) in {n} cases, also for i > t. The finite version in "
        f"{tally['fin']} populations: {tally['hits']} odd survivors with a crossing lie in {tally['orig']} original labels and "
        f"{tally['late']} labels at t + n; the destination label at t fixes the source label at t + n; the difference is paid by half of "
        f"the increase of the squares")
    # display (25.4)
    rnd = random.Random(25); n = 0
    for t in (10, 12, 14, 16, 18, 20, 23, 26):
        X, C = cutoff_np(t); pop = Pop(t, X); u = sorted(np.unique(pop.key[1:X + 1][pop.marked[1:X + 1]], return_counts=True)[1].tolist())
        N = sum(u); M = Fr(C, N); assert sum(v * v for v in u) == C
        for trial in range(60):
            k = rnd.randint(1, len(u)); S = rnd.sample(u, k) if trial % 3 else (u[:k] if trial % 2 else u[-k:])
            eta = Fr(len(S), C); pp = Fr(sum(v * v for v in S), C)
            bound = min(1.0, ((sqrt(eta) + sqrt(eta + 4 * (1 - 1 / M))) / 2) ** 2)
            assert Fr(sum(S), C) <= sqrt(eta * pp) + 1e-12 and float(pp) <= bound + 1e-12; n += 1
    say(f"25.2  display (25.4) on {n} sets of labels at true maxima")

# =========================================================================================================
# Section 25.3: Corollary 25.3
# =========================================================================================================
def level_cost(tau, J, f, c, rho0, tail, shift=128, rho=RHO):
    """sum_{i <= J} (tau/8)^i [(z_i^(3/2) + 1/32768)^2 + f v_i^3 / 64 + c rho^3] + tail (tau/8)^(J+1), with z_i^(3/2) rounded up"""
    tot = tail * (tau / 8) ** (J + 1)
    for i in range(J + 1):
        v = Fr(3, 2) + Fr(2 ** i, 2 ** 21); z = max(v + Fr(shift * 2 ** i, 2 ** 20), (rho if i else rho0) * v)
        tot += (tau / 8) ** i * ((sq_up(z ** 3) + Fr(1, 32768)) ** 2 + f * v ** 3 / 64 + c * rho ** 3)
    return tot

def geo(x, J): return sum(x ** i for i in range(J + 1))
def printed(lower, text):
    """the printed number is a strict lower bound and is the value cut after its last printed digit"""
    unit = Fr(1, 10 ** len(text.split(".")[1])); return Fr(text) < lower < Fr(text) + unit

def sec253():
    # the integer inequality at a common deadline (scaled by 10)
    least = None; need = 0; n = 0
    for name in XI:
        Lq = [Lstar(name, l) for l in range(0, 40)]; assert all(Lq[l] ** 2 >= 9 * l + 2 * l * (l - 1) and Lq[l] >= 2 * l for l in range(40))
        for e in range(0, 45):
            for r in range(0, 13):
                for j in range(0, 13):
                    for l in range(0, 13):
                        k = e + r + j + l; d = 2 * r + j + Lq[l]
                        slack = 106 * e * e + 50 * r * r + 80 * j * j + 10 * d * d - 8 * k * k - 82 * k; n += 1
                        v = r + j + l; assert 50 * r * r + 80 * j * j + 10 * d * d >= 10 * (9 * v + 2 * v * (v - 1))
                        assert slack >= 98 * e * e - 82 * e + 12 * v * (v - 1) - 16 * e * v >= 0
                        least = slack if least is None else min(least, slack)
        for e in range(0, 16):
            for g in range(1, 70):
                for r in range(0, 4):
                    for j in range(0, 4):
                        for l in range(0, 4):
                            k = e + r + j + l + g; d = 2 * r + j + Lq[l] + g; n += 1
                            short = 8 * k * k + 82 * k - (106 * e * e + 50 * r * r + 80 * j * j + 10 * d * d)
                            assert short <= 1480; need = max(need, short)
    assert least == 0 and Fr(82, 10) ** 2 / (4 * (Fr(53, 58) - Fr(4, 5))) == Fr(48749, 330) < 148 and 1470 < need <= 1480
    say(f"25.3  the integer inequality at a common deadline in {n} cases for the two tests: least slack 0 without a pass; with a pass "
        f"the indicator must pay up to {need / 10} (the real maximum is 48749/330 = {float(Fr(48749, 330)):.4f}), so 148 suffices and 147 does not")
    # the bracket and the two rows at a common deadline
    w = Fr(1, 11585) + Fr(512, 262143); v0 = Fr(3, 2) + Fr(1, 2 ** 21); z0 = v0 + Fr(64, 2 ** 20)
    bracket = Fr(106, 80) + z0 ** 3 + v0 ** 3 * (Fr(5, 64) + 8 * w * w); assert Fr(49641, 10 ** 4) < bracket < Fr(49642, 10 ** 4)
    rows = []
    for M, K, L, text in ((Fr(195, 100), Fr(1), 20, "0.00014"), (Fr(2), Fr(8, 10), 12, "0.00028")):
        lower = (Fr(8, 10) + Fr(82, 10) / M + 1 - K - Fr(49642, 10 ** 4)) / 148 - (RHO / L) ** 3
        assert printed(lower, text); rows.append(f"{float(lower):.3e}")
    say(f"25.3  the bracket is {float(bracket):.7f} < 4.9642; the two rows at a common deadline: " + ", ".join(rows))
    # the component: the integer inequality for the two rows of coefficients
    out = []
    for a, tau, D, J, ceiling in ((Fr(0), Fr(88, 81), 25, 2, "4.427943"), (Fr(3, 10), Fr(23, 20), 64, 3, "4.460335")):
        A = a + Fr(1, 8); b = 10 - a; least = None; need = Fr(0); n = 0
        g1 = b * b / (4 * (1 - a)) + b * b * max(1 / (1 - a) - tau, 0) ** 2 / (4 * (tau * A - a / (1 - a)))
        assert 1 - a > 0 and tau * A - a / (1 - a) > 0 and g1 <= D and tau * (A + b) >= 11 + 2 * a
        for name in XI:
            for e in range(0, 45):
                for r in range(0, 26):
                    for l in range(0, 26):
                        k = e + r + l; n += 1
                        slack = tau * (A * e * e + b * e) + 5 * r * r + (2 * r + Lstar(name, l)) ** 2 + (1 if (k == 1 and e == 0) else 0) - a * k * k - b * k
                        assert slack >= 0; least = slack if least is None else min(least, slack)
            for e in range(0, 45):
                for g in range(1, 60):
                    for r in range(0, 4):
                        for l in range(0, 4):
                            k = e + r + l + g; n += 1
                            short = a * k * k + b * k - tau * (A * e * e + b * e) - 5 * r * r - (2 * r + Lstar(name, l) + g) ** 2
                            assert short <= D; need = max(need, short)
        assert least == 0 and D - 1 < need <= g1
        cost = level_cost(tau, J, 5, Fr(1, 8), 1, A + b); assert Fr(ceiling) - Fr(1, 10 ** 6) < cost < Fr(ceiling)
        out.append((a, tau, D, J, A, b, cost, Fr(ceiling), g1, need, n))
    (a, tau, D, J, A, b, cost, ceil1, g1, need, n) = out[0]; assert g1 == 25 and tau * (A + b) == 11
    assert out[1][8] == Fr(2154661, 33700)
    say(f"25.3  the component inequality in {out[0][10] + out[1][10]} cases for the two rows and the two tests: least slack 0 without a pass; "
        f"with a pass the indicator must pay up to {float(out[0][9]):.4f} and {float(out[1][9]):.4f} (real maxima 25 and 2154661/33700 = "
        f"{float(out[1][8]):.4f}), so D = 25 and D = 64 are the least integers that work")
    rows = []
    for (row, M, L, text) in ((0, Fr(2), 4, "0.0022"), (0, Fr(225, 100), 8, "0.00091"), (1, Fr(24, 10), 27, "0.000006")):
        a, tau, D, J, A, b, cost, ceiling, g1, need, n = out[row]
        lower = ((A + b / M - ceiling) / (D + 1) - (RHO / L) ** 3 * geo(tau / 8, J)) / geo(tau, J)
        assert printed(lower, text); rows.append(f"{float(lower):.3e}")
    say(f"25.3  the two cost ceilings: {float(out[0][6]):.8f} < 4.427943 and {float(out[1][6]):.8f} < 4.460335; the three component rows: "
        + ", ".join(rows))

# =========================================================================================================
# Section 25.4: the parity test of Lemma 25.4
# =========================================================================================================
LOG2_3 = float(mp.log(3, 2))
FL3 = [bl(3 ** m) - 1 for m in range(0, 1300)]                        # floor(m log2 3)
DLIST = (2, 3, 4, 5, 6, 8, 10, 12, 14)
_RD = {}

def rule_data(bits):
    """For a parity word: the time i of the largest multiplier, d, r, g, (1 + 2^-d A_i)^2 and theta, all exact."""
    if bits in _RD: return _RD[bits]
    ell = len(bits); J = [0]
    for b in bits: J.append(J[-1] + b)
    i = 0
    for j in range(1, ell + 1):
        if 2 ** j * 3 ** J[i] > 2 ** i * 3 ** J[j]: i = j                 # q_j > q_i; equality is impossible for j != i
    d = i - bl(3 ** J[i]) if J[i] else i
    assert 2 ** d * 3 ** J[i] <= 2 ** i < 2 ** (d + 1) * 3 ** J[i]
    r = ell - i; g = bl(1 + min(i, r)) - 1
    A = sum(Fr(2 ** k, 3 ** J[k]) for k in range(i) if bits[k]) / 3      # the correction, by its additive recurrence
    hs = [Fr(1, 2 ** ((FL3[J[i + u] - J[i]] - u) // 8)) for u in range(r + 1)]
    assert all(FL3[J[i + u] - J[i]] - u >= 0 for u in range(r + 1))
    Lr = 1 + sum(hs[:r]); theta = hs[r] / (Lr * (Lr + hs[r]))
    _RD[bits] = (i, d, r, g, (1 + A / 2 ** d) ** 2, theta, A); return _RD[bits]

def Dg_of(D, g): return D + g + 4 * bl(g)
def discarded(dat, D):
    """display (25.7): d >= D_g and 4 * 2^floor((d - D_g)/4) * omega >= 1"""
    i, d, r, g, lam, theta, A = dat; Dg = Dg_of(D, g)
    return d >= Dg and 4 * 2 ** ((d - Dg) // 4) * theta >= lam

def rule_vec(ell):
    """The same quantities for all 2^ell words at once, in floating point."""
    n = 1 << ell; w = np.arange(n, dtype=np.int64)
    best = np.zeros(n); arg = np.zeros(n, dtype=np.int64); Jc = np.zeros(n, dtype=np.int64)
    for j in range(1, ell + 1):
        Jc += (w >> (j - 1)) & 1; Bj = j - Jc * LOG2_3; upd = Bj > best; best[upd] = Bj[upd]; arg[upd] = j
    d = np.floor(best).astype(np.int64); r = ell - arg; mn = 1 + np.minimum(arg, r); g = np.zeros(n, dtype=np.int64)
    for k in range(1, 8): g += mn >= (1 << k)
    A = np.zeros(n); Lr = np.ones(n); hr = np.ones(n); Jc[:] = 0
    for j in range(0, ell + 1):
        Bj = j - Jc * LOG2_3; h = np.where(j >= arg, 2.0 ** (-np.floor((best - Bj) / 8.0)), 0.0)
        if j < ell:
            Lr += h; bit = (w >> j) & 1; A += np.where((j < arg) & (bit == 1), 2.0 ** Bj / 3.0, 0.0); Jc += bit
        else: hr = h
    return arg, d, r, g, (1.0 + A / 2.0 ** d) ** 2, hr / (Lr * (Lr + hr))

def rule_bits(bits):
    """The same quantities for the rows of a matrix of parities, with the correction already divided by 2^d and B at the end."""
    n, ell = bits.shape; best = np.zeros(n); arg = np.zeros(n, dtype=np.int64); Jc = np.zeros(n, dtype=np.int64)
    for j in range(1, ell + 1):
        Jc += bits[:, j - 1]; Bj = j - Jc * LOG2_3; upd = Bj > best; best[upd] = Bj[upd]; arg[upd] = j
    Bend = ell - Jc * LOG2_3; d = np.floor(best).astype(np.int64); r = ell - arg; mn = 1 + np.minimum(arg, r); g = np.zeros(n, dtype=np.int64)
    for k in range(1, 14): g += mn >= (1 << k)
    A = np.zeros(n); Lr = np.ones(n); hr = np.ones(n); Jc[:] = 0
    for j in range(0, ell + 1):
        Bj = j - Jc * LOG2_3; h = np.where(j >= arg, 2.0 ** (-np.floor((best - Bj) / 8.0)), 0.0)
        if j < ell:
            Lr += h; bit = bits[:, j]; A += np.where((j < arg) & (bit == 1), 2.0 ** (Bj - d) / 3.0, 0.0); Jc += bit
        else: hr = h
    return arg, d, r, g, (1.0 + A) ** 2, hr / (Lr * (Lr + hr)), Jc

def sampled(ell, nsamp, rng, q, sigma, Ds):
    """R_{l,D} / 2^(sigma l) estimated from words drawn with odd probability q: the mean over the sample of the reciprocal
    probability of the word, divided by 2^(sigma l), on retained words (an unbiased estimate for every q)"""
    acc = {D: [] for D in Ds}; chunk = 50000
    for c in range(nsamp // chunk):
        arg, d, r, g, lam, theta, J = rule_bits((rng.random((chunk, ell)) < q).astype(np.int64))
        wt = 2.0 ** (-J * np.log2(q) - (ell - J) * np.log2(1 - q) - sigma * ell)
        for D in Ds:
            Dg = D + g + 4 * BLG[g]; ok = d >= Dg; disc = ok & (4.0 * 2.0 ** np.where(ok, (d - Dg) // 4, 0) * theta >= lam)
            acc[D].append(np.where(disc, 0.0, wt))
    out = {}
    for D in Ds: wts = np.concatenate(acc[D]); out[D] = (float(wts.mean()), float(wts.std() / sqrt(len(wts))))
    return out

BLG = np.array([bl(g) for g in range(64)])
def count_retained(vec, D, ell):
    arg, d, r, g, lam, theta = vec; Dg = D + g + 4 * BLG[g]; ok = d >= Dg
    thr = 4.0 * 2.0 ** np.where(ok, (d - Dg) // 4, 0) * theta; disc = ok & (thr >= lam)
    near = np.flatnonzero(ok & (np.abs(thr - lam) <= 1e-9 * lam)).tolist()
    for wi in near: disc[wi] = discarded(rule_data(tuple((wi >> k) & 1 for k in range(ell))), D)     # ties decided exactly
    return (1 << ell) - int(disc.sum()), len(near)

def lemma254_population(t, X, ell, D, tally):
    """The steps of the first part of the proof of Lemma 25.4 at a fixed cutoff X >= 2^(ell - 1)."""
    assert 1 <= ell <= bl(X - 1)
    pop = Pop(t, X); arr = pop.arrivals(ell); N = {}; bygd = defaultdict(lambda: defaultdict(int)); times = defaultdict(set)
    allv = defaultdict(int)
    for x in range(1, X + 1):
        dat = rule_data(word(x, ell))
        if not discarded(dat, D): continue
        i, d, r, g, lam, theta, A = dat; y, J = lab(x, i); q = Fr(2 ** i, 3 ** J)
        assert i >= 1 and lab(x, i - 1)[0] % 2 == 0 and A == q * y - x and 3 * A <= 2 ** (i - 1) - 1 and 3 * A <= X   # the last step is even
        assert 3 * y * 2 ** d <= 4 * X and 2 ** d <= q < 2 ** (d + 1)
        c, th = N.get((g, d, i, y), (0, theta)); assert th == theta; N[(g, d, i, y)] = (c + 1, theta)
        times[g].add(i)
        if pop.marked[x] and not arr[x]: bygd[(g, d)][int(pop.key[x])] += 1; allv[int(pop.key[x])] += 1
    per_y = defaultdict(lambda: [0, Fr(0)])
    for (g, d, i, y), (c, theta) in N.items():
        s = (d - Dg_of(D, g)) // 4; assert s >= 0
        assert c <= Fr(4, 3) * 2 ** (d + s) * theta and c <= 2 ** d * (2 ** (1 + s / 2) * sqrt(theta) - 1 + 2.0 ** -d) + 1e-9
        per_y[(g, d, y)][0] += c; per_y[(g, d, y)][1] += theta
    for (g, d, y), (c, th) in per_y.items():
        assert th <= 1 and c <= Fr(4, 3) * 2 ** (d + (d - Dg_of(D, g)) // 4)               # the sum over lengths at one destination
    assert all(len(v) <= 2 ** (g + 1) for g, v in times.items())
    total = 0.0
    for (g, d), vec in bygd.items():
        s = (d - Dg_of(D, g)) // 4; CV = pop.C(Fr(4 * X, 3 * 2 ** d))
        assert 9 * sum(v * v for v in vec.values()) <= 2 ** (g + 1) * 16 * 4 ** (d + s) * CV   # the Cauchy factor over times
        total += sqrt(2 ** (g + 1) * CV) * 4 / 3 * 2 ** (d + s)
    nrm = sqrt(sum(v * v for v in allv.values())); assert nrm <= total * (1 + 1e-12)
    tally['pops'] += 1; tally['disc'] += sum(c for c, th in N.values()); tally['dest'] += len(per_y)
    return nrm

def walk_ratio(nmax, sign, p):
    """the largest ratio of P(stay >= 0 for n steps, end in [y, y + 1)) to (1 + x)(1 + y)(1 + n)^(-3/2)"""
    c = LOG2_3 - 1; worst = 0.0; o = np.arange(nmax + 2)
    for x in (0.0, 1.0, 3.0, 10.0):
        prob = np.zeros(nmax + 2); prob[0] = 1.0
        for k in range(1, nmax + 1):
            new = np.zeros(nmax + 2); new[:k + 1] = prob[:k + 1] * (1 - p); new[1:k + 1] += prob[:k] * p
            pos = x + sign * ((k - o) - o * c); new[(pos < 0) | (o > k)] = 0.0; prob = new
            live = np.flatnonzero(prob > 0)
            if len(live):
                binned = np.bincount(np.floor(pos[live]).astype(np.int64), weights=prob[live])
                yy = np.arange(len(binned)); worst = max(worst, float(np.max(binned / ((1 + x) * (1 + yy) * (1.0 + k) ** -1.5))))
    return worst

def sec254():
    p = mp.log(2) / mp.log(3); sigma = -(p * mp.log(p, 2) + (1 - p) * mp.log(1 - p, 2)); kappa = mp.log(p / (1 - p), 3)
    assert mp.mpf('0.63') < p < mp.mpf('0.631') and mp.mpf(1) / 4 < kappa < mp.mpf(1) / 2
    for pp in (mp.mpf('0.63'), mp.mpf('0.631')): assert mp.mpf(1) / 4 < mp.log(pp / (1 - pp), 3) < mp.mpf(1) / 2
    assert abs((1 - p) + p * (1 - mp.log(3, 2))) < mp.mpf(10) ** -35                      # centered increments
    for (ell, J) in ((1, 0), (1, 1), (7, 3), (40, 25), (200, 126)):                          # the reciprocal probability of a word
        assert abs(mp.log(p ** -J * (1 - p) ** -(ell - J), 2) - (sigma * ell + kappa * (ell - J * mp.log(3, 2)))) < mp.mpf(10) ** -30
    coef = mp.sqrt(2) * (mp.mpf(4) / 3) ** mp.mpf(2.5) * (2 * sum(mp.mpf(2) ** (-mp.mpf(j) / 2) for j in range(4))) * mp.mpf(3) / 2
    assert coef < 23
    for K in range(1, 13): assert sum(Fr(1, 4 ** bl(g)) for g in range(0, 2 ** K)) == Fr(3, 2) - Fr(1, 2 ** (K + 1))
    for m in range(1, 30):
        part = sum(mp.mpf(2) ** (-mp.mpf(j) / 2 + j // 4) for j in range(4 * m))
        assert abs(part - sum(mp.mpf(2) ** (-mp.mpf(c) / 2) for c in range(4)) * (2 - mp.mpf(2) ** (1 - m))) < mp.mpf(10) ** -30
    for ell in range(1, 300):
        cnt = defaultdict(int)
        for i in range(0, ell + 1): cnt[bl(1 + min(i, ell - i)) - 1] += 1
        assert all(v <= 2 ** (g + 1) for g, v in cnt.items())
    say(f"25.4  p = {mp.nstr(p, 9)}, sigma = {mp.nstr(sigma, 9)}, kappa = {mp.nstr(kappa, 9)} (between 1/4 and 1/2 for every p between "
        f"0.63 and 0.631); centered increments; reciprocal probability 2^(sigma l + kappa B_l); the coefficient is {mp.nstr(coef, 8)} < 23; "
        f"the two series; at most 2^(g+1) times in a group")
    # the rule (25.7): exact count of retained words, and the same count for all words at once
    Rb = {}
    for ell in range(1, 13):
        dats = [rule_data(bits) for bits in itertools.product((0, 1), repeat=ell)]
        for D in DLIST: Rb[(ell, D)] = sum(1 for dat in dats if not discarded(dat, D))
        assert all(dat[5] <= 1 and dat[4] >= 1 for dat in dats)                              # theta <= 1, so omega <= 1
    Rv = {}; ties = 0; TOP = 22
    for ell in range(1, TOP + 1):
        vec = rule_vec(ell)
        for D in DLIST:
            Rv[(ell, D)], nt = count_retained(vec, D, ell); ties += nt
    assert all(Rv[k] == Rb[k] for k in Rb)
    bound = lambda ell, D: (1 + D) * mp.mpf(2) ** (kappa * D + sigma * ell) * (1 + mp.mpf(ell)) ** mp.mpf(-1.5)
    lines = []
    for D in (2, 6, 14):
        ratios = [float(Rv[(ell, D)] / bound(ell, D)) for ell in range(1, TOP + 1)]
        assert all(ratios[k] < ratios[k + 1] for k in range(11, TOP - 1))                   # still rising at the end of the range
        lines.append(f"D = {D}: R = {Rv[(12, D)]} of 4096 and {Rv[(TOP, D)]} of {2 ** TOP} "
                     f"({100 * Rv[(TOP, D)] / 2 ** TOP:.1f} per cent), ratio to the right side of (25.6) {ratios[11]:.3g} and {ratios[-1]:.3g}")
    say(f"25.4  the rule (25.7): retained words counted exactly for lengths up to 12 and again for all words at once up to length {TOP} "
        f"(the two counts agree; {ties} near ties decided exactly). At lengths 12 and {TOP}: " + "; ".join(lines))
    globals()['RTAB'] = Rv
    # longer words, by sampling with odd probability p (the measure of the proof)
    full = np.array([[(wi >> k) & 1 for k in range(12)] for wi in range(4096)], dtype=np.int64)
    arg, d, r, g, lam, theta, Jtot = rule_bits(full)
    for D in DLIST:
        Dg = D + g + 4 * BLG[g]; ok = d >= Dg
        assert 4096 - int((ok & (4.0 * 2.0 ** np.where(ok, (d - Dg) // 4, 0) * theta >= lam)).sum()) == Rb[(12, D)]
    rng = np.random.default_rng(254); fp, fk, fs = float(p), float(kappa), float(sigma); est = {}
    QS = {22: 0.5, 50: 0.52, 100: 0.54, 200: 0.54, 400: 0.55, 800: 0.57}                    # sampling measures with small variance
    for ell, q in QS.items(): est[ell] = sampled(ell, 200000, rng, q, fs, (2, 6, 14))
    for q in (fp, 0.6, 0.5):                                                                # the sampler against the exact count
        chk = sampled(22, 100000, rng, q, fs, (2, 6, 14))
        for D in (2, 6, 14): assert abs(chk[D][0] - Rv[(22, D)] / 2 ** (fs * 22)) <= 5 * chk[D][1]
    # the fast rule against the exact rule on long words (there the divisor 8, larger s and larger g matter)
    nlong = ndisc = 0; seen_e = seen_s = seen_g = 0
    for ell, q in ((40, 0.5), (120, 0.5), (120, 0.6), (400, 0.55), (400, fp), (800, 0.57)):
        bits = (rng.random((60, ell)) < q).astype(np.int64); arg, d, r, g, lam, theta, Jtot = rule_bits(bits)
        for k in range(60):
            dat = rule_data(tuple(int(b) for b in bits[k])); i0, d0, r0, g0, lam0, th0, A0 = dat
            assert (i0, d0, r0, g0) == (int(arg[k]), int(d[k]), int(r[k]), int(g[k]))
            assert abs(float(lam0) - lam[k]) <= 1e-9 * lam[k] and abs(float(th0) - theta[k]) <= 1e-9 * theta[k]
            Jk = np.concatenate(([0], np.cumsum(bits[k])))
            seen_e = max(seen_e, max((FL3[int(Jk[i0 + u] - Jk[i0])] - u) // 8 for u in range(r0 + 1))); seen_g = max(seen_g, g0)
            for D in DLIST:
                Dg = Dg_of(D, g0)
                if d0 >= Dg:
                    thr = 4.0 * 2.0 ** ((d0 - Dg) // 4) * theta[k]; seen_s = max(seen_s, (d0 - Dg) // 4)
                    if abs(thr - lam[k]) > 1e-9 * lam[k]: assert discarded(dat, D) == (thr >= lam[k]); ndisc += discarded(dat, D)
            nlong += 1
    assert seen_e >= 3 and seen_s >= 8 and seen_g >= 7 and ndisc > 100
    ratio = lambda ell, D, v: v * (1 + ell) ** 1.5 / ((1 + D) * 2 ** (fk * D))
    for D in (2, 6, 14):
        assert all(est[ell][D][1] < 0.06 * est[ell][D][0] for ell in QS)
        for a, b in ((22, 50), (50, 100), (100, 200), (200, 400), (400, 800)):
            assert ratio(b, D, est[b][D][0] - 3 * est[b][D][1]) > ratio(a, D, est[a][D][0] + 3 * est[a][D][1])   # the ratio keeps rising
    assert ratio(800, 2, est[800][2][0] - 3 * est[800][2][1]) > 10 ** 10
    tail = mp.nsum(lambda gg: (1 + gg) ** (1 + 4 * kappa) * mp.mpf(2) ** ((kappa - mp.mpf(1) / 2) * gg), [0, mp.inf])
    peak = (1 + 4 * kappa) / ((mp.mpf(1) / 2 - kappa) * mp.log(2))
    assert mp.mpf(10) ** 8 < tail < mp.mpf(10) ** 10 and 300 < peak < 400
    share = lambda ell, D: est[ell][D][0] * 2 ** (-(1 - fs) * ell)
    assert share(200, 2) < 0.3 < share(100, 2) and share(800, 14) < 1e-4 < share(400, 14)
    say("25.4  longer words, 200000 samples at each length: R / 2^(sigma l) with its standard error, the share of all words that is "
        "retained, and the ratio of R to the right side of (25.6). " + "; ".join(
            f"l = {ell}: " + ", ".join(f"D = {D}: {est[ell][D][0]:.3g} +- {est[ell][D][1]:.2g}, share {share(ell, D):.2g}, "
                                        f"ratio {ratio(ell, D, est[ell][D][0]):.3g}" for D in (2, 14)) for ell in (50, 100, 200, 400, 800)))
    say(f"25.4  the fast rule agrees with the exact rule on {nlong} random words of lengths 40 to 800 (time of the maximum, d, g, the two "
        f"factors and {ndisc} discards; exponents of h_u up to {seen_e}, s up to {seen_s}, g up to {seen_g})")
    say(f"25.4  the last series of the proof, sum over g of (1 + g)^(1 + 4 kappa) 2^((kappa - 1/2) g), has the value {mp.nstr(tail, 4)}; "
        f"its terms grow up to g = {mp.nstr(peak, 4)}, and kappa - 1/2 = {mp.nstr(kappa - mp.mpf(1) / 2, 4)}")
    # retained starting integers in complete residue systems; the correction as a function of the word
    n = 0
    for ell in (5, 8, 11):
        for x0 in (0, 12345, 10 ** 6 + 7, 3 ** 40):
            for D in (2, 3):
                kept = 0; seen = set()
                for x in range(x0 + 1, x0 + 2 ** ell + 1):
                    bits = word(x, ell); dat = rule_data(bits); seen.add(bits)
                    i = dat[0]; y, J = lab(x, i); assert dat[6] == Fr(2 ** i, 3 ** J) * y - x; kept += not discarded(dat, D); n += 1
                assert len(seen) == 2 ** ell and kept == Rv[(ell, D)]
    say(f"25.4  in 24 complete residue systems ({n} integers) each word occurs once, the correction is the one of the word, "
        f"and the number of retained integers is R")
    # the first part of the proof on real populations
    tally = defaultdict(int); worst = 0.0
    for t in (12, 30):
        for (X, ell) in ((4096, 12), (4096, 9), (3000, 12), (2048, 6), (4096, 7)):
            for D in (2, 3, 4): lemma254_population(t, X, ell, D, tally)
    for t in (10, 12, 14, 16, 18, 20, 23, 26):                                              # part 1 as stated, at true maxima
        X, C = cutoff_np(t)
        for ell in range(1, bl(X - 1) + 1):
            for D in (2, 3, 4):
                nrm = lemma254_population(t, X, ell, D, tally); assert nrm <= 23 * 2 ** (-D / 2) * sqrt(C); tally['peak'] += 1
    say(f"25.4  the first part of the proof on {tally['pops']} real populations ({tally['disc']} discarded integers at {tally['dest']} "
        f"triples (g, d, destination)): the count at one destination and time, the sum over lengths, the factor 2^(g+1) and the norm "
        f"by groups; the stated bound in {tally['peak']} cases at true maxima")
    w1 = walk_ratio(700, 1, float(p)); w2 = walk_ratio(700, -1, float(p))
    say(f"25.4  display (25.8) for walks of up to 700 steps from 0, 1, 3 and 10: the probability divided by (1 + x)(1 + y)(1 + n)^(-3/2) "
        f"is at most {w1:.2f} and {w2:.2f} for the two signs")
    return sigma, kappa

# =========================================================================================================
# Section 25.5: Theorem 25.5
# =========================================================================================================
def thm255_peak(t, tally, rnd):
    X, C = cutoff_np(t); pop = Pop(t, X); marked = [x for x in range(1, X + 1) if pop.marked[x]]; key = {x: int(pop.key[x]) for x in marked}
    u = defaultdict(int)
    for x in marked: u[key[x]] += 1
    N = len(marked); M = C / N
    for n in sorted({1, 2, 3, 5, t}):
        arr = pop.arrivals(n); E = sum(v * v for k, v in u.items() if any(arr[x] for x in marked if key[x] == k)); e = E / C
        lamn = {x: lab(x, n) for x in marked}; cells = defaultdict(int)
        for x in marked: cells[(key[x], lamn[x])] += 1
        Pstar = sum(v * v for v in cells.values()) / C; assert Pstar <= 2 ** n / M + 1e-12 and (n != t or Pstar == 1)
        for ell in range(1, min(n, bl(X - 1)) + 1):
            Wc = 2 ** ell
            for D in (2, 6, 14):
                R = RTAB[(ell, D)]
                delta = 23 * 2 ** (-D / 2) + (3.271 * R * ((X + Wc) / X) ** 1.5 * (n / (4 * Wc - 1)) ** 1.5 if Wc < X else 0.0)
                assert Pstar <= e + delta * sqrt(Pstar) + R / M + 1e-12                       # display (25.10)
                for chosen in (marked, [x for x in marked if x % 2], rnd.sample(marked, max(1, N // 2))):
                    g = defaultdict(int); cls = defaultdict(set)
                    for x in chosen: g[key[x]] += 1; cls[key[x]].add(lamn[x])
                    m = sum(u[k] * v for k, v in g.items()) / C; pfr = sum(u[k] ** 2 for k in g) / C
                    assert m <= e + delta * sqrt(pfr) + sum(u[k] * min(u[k], R * len(cls[k])) for k in g) / C + 1e-12   # display (25.9)
                    tally['peak'] += 1

def thm255_classes(t, X, n, ell, D, tally):
    """After the removals in the proof of Theorem 25.5, every class with a given T^n x and J_n(x) has at most R members."""
    pop = Pop(t, X); arr = pop.arrivals(n); Wc = 2 ** ell; R = RTAB[(ell, D)]; assert ell <= min(n, bl(X - 1))
    cls = defaultdict(list); size = defaultdict(int); kept = defaultdict(int); N = 0
    for x in range(1, X + 1):
        if not pop.marked[x]: continue
        N += 1
        if arr[x]: continue
        y, J = lab(x, n); q = Fr(2 ** n, 3 ** J); cell = (int(pop.key[x]), y, J); size[cell] += 1
        if discarded(rule_data(word(x, ell)), D): continue
        if Wc < X and q * y - x >= Wc: continue
        cls[(y, J)].append(x); kept[cell] += 1
        if Wc < X: assert q * y - Wc < x <= q * y
    big = max((len(v) for v in cls.values()), default=0); assert big <= R
    assert sum(size[c] * kept[c] for c in size) <= N * R
    tally['cls'] += 1; tally['big'] = max(tally['big'], big / R)

def sec255(sigma):
    alpha = 3 * sigma / (3 - 2 * sigma); assert trunc(alpha, 6) == 2590578
    tally = defaultdict(float); rnd = random.Random(255)
    for t in (10, 12, 14, 16, 18, 20, 23, 26): thm255_peak(t, tally, rnd)
    for t in (9, 20):
        for (X, n, ell, D) in ((3000, 8, 6, 2), (4096, 12, 9, 2), (4096, 12, 12, 3), (4096, 20, 12, 2), (3000, 6, 4, 2), (4096, 30, 10, 4)):
            thm255_classes(t, X, n, ell, D, tally)
    say(f"25.5  alpha = {mp.nstr(alpha, 10)}; displays (25.9) and (25.10) in {int(tally['peak'])} cases at true maxima (three choices of "
        f"starting integers each); in {int(tally['cls'])} populations at fixed cutoffs every class left after the removals has at most "
        f"R members (the largest reaches {tally['big']:.3f} of R)")

# =========================================================================================================
# Section 25.6: the exponents of Lemma 25.6 and Theorem 25.7
# =========================================================================================================
def sec256(sigma):
    beta = (1 - sigma) / (3 - sigma); gamma = 3 / (3 - sigma); a = sigma * beta; b = mp.mpf(3) / 2 + sigma * gamma
    nu = sigma - a * (3 - 2 * sigma) / (1 - a); eta = (b + 3 * a / 2) / (1 - a); tiny = mp.mpf(10) ** -30
    assert trunc(nu, 6) == 923839 and trunc(eta, 6) == 2994372 and 1 - 3 * beta > 0 and abs(1 - 3 * beta - 2 * sigma / (3 - sigma)) < tiny
    assert abs(2 / (3 - sigma) - 1 + beta) < tiny and abs(-3 * (sigma - 1) / (2 * (3 - sigma)) - mp.mpf(3) / 2 + gamma) < tiny     # the split at Z_*
    assert abs(-b - a * (b + mp.mpf(3) / 2) / (1 - a) + eta) < tiny                                   # eliminating P
    assert abs(2 * sigma - a * (3 - 2 * sigma) / (1 - a) - (nu + sigma)) < tiny and abs((b + mp.mpf(3) / 2) / (1 - a) - eta - mp.mpf(3) / 2) < tiny
    assert abs((3 - sigma) * beta - (1 - sigma)) < tiny and abs(3 * beta / 2 + gamma - mp.mpf(3) / 2) < tiny   # the bound for one lap
    assert (1 - Fr(46, 128)) ** 2 >= Fr(1, 4) and 4 * Fr(23, 128) ** 2 < 1
    series = lambda D: 4 * (mp.mpf(4) / 3) ** sigma * mp.nsum(lambda d: mp.mpf(2) ** ((d - D) / 4 - d * sigma) * (1 + d) ** mp.mpf(1.5), [D, mp.inf])
    Dmin = next(D for D in range(2, 40) if series(D) < mp.mpf(1) / 2)
    assert all(series(D) < mp.mpf(1) / 2 for D in range(Dmin, 40))
    say(f"25.6  beta = {mp.nstr(beta, 8)}, gamma = {mp.nstr(gamma, 8)}, nu = {mp.nstr(nu, 9)}, eta = {mp.nstr(eta, 9)}; the exponent "
        f"identities of the two proofs; the coefficient in the proof of Lemma 25.6 is below 1/2 from D = {Dmin} on "
        f"({mp.nstr(series(Dmin), 4)}); (82/128)^2 > 1/4")

# =========================================================================================================
# Section 25.7: Proposition 25.8
# =========================================================================================================
def first_common(y, yp, n):
    for h in range(0, n + 1):
        if lab(y, h) == lab(yp, h): return h
    raise AssertionError("no common label")

def prop258_population(t, X, rho, tally):
    pop = Levels(t, X); Y, n = pop.Y, pop.n
    lists = {lam: pop.D(lam, Y) for lam in pop.mem}
    # D(n'): pairs of a list still separated at n'
    hs = {}
    for lam, Dl in lists.items():
        for a in range(len(Dl)):
            for b in range(a + 1, len(Dl)): hs[(Dl[a], Dl[b])] = first_common(Dl[a], Dl[b], n)
    def Dsep(m):
        tot = 0
        for lam, Dl in lists.items():
            sub = defaultdict(int)
            for y in Dl: sub[lab(y, m)] += 1
            tot += len(Dl) ** 2 - sum(v * v for v in sub.values())
        return tot
    for m in (0, 1, n // 3, n // 2, n - 1, n): assert Dsep(m) == 2 * sum(1 for h in hs.values() if h > m)
    assert Dsep(n) == 0
    for name in XI:
        Es = []; norms = 0
        for i in (1, 2):
            Xi = X >> i; Yi = (3 * Xi + 1) // 2; Zi = min(Y, int(rho * Yi)); Ei = set()
            for lam in pop.mem:
                inf = pop.info(lam); singles = [y for y in inf if y % 3 == 2 and y <= Yi and inf[y][2]]
                failing = [y for y in singles if inf[y][3][name] is not None]
                cells = {inf[y][3][name] for y in failing}; union = set().union(*[set(c[1]) for c in cells]) if cells else set()
                above = [y for y in union if y % 3 != 2 and y > rho * Yi]
                four = [y for y, (ee, J, single, fail) in inf.items() if J >= 2 and ee[0] < 2 and ee[1] < 2]
                bi = sum(1 for y in four if y % 3 != 2 and y <= Zi)
                lmax = max(l for l in range(0, bi + 2) if Lstar(name, l) - l <= bi)
                Pi = max(len(singles) - (len(singles) - len(failing)) - lmax, 0)
                assert len(failing) >= Pi and len(above) >= Pi                                  # each factor has at least P_i members
                norms += Pi * Pi; tally['deficit'] += Pi > 0
                Ei |= {(y, yp) for y in failing for yp in above}
            Es.append(Ei)
        E1, E2 = Es; assert norms <= len(E1) + len(E2) == len(E1 | E2) + len(E1 & E2)
        Y1 = (3 * (X >> 1) + 1) // 2; Y2 = (3 * (X >> 2) + 1) // 2; assert Y1 >= 2 * Y2 - 1
        for (y, yp) in E1 | E2:
            assert y < yp and yp > rho * y and (y, yp) in hs
            h = hs[(y, yp)]; st = steps(y, h); prod = Fr(1)
            for (v, J, q, A) in st[:h]:
                if v % 2: prod *= 1 + Fr(1, 3 * v)
            assert Fr(yp, y) <= prod and float(prod) <= mp.exp(mp.mpf(h) / (3 * min(s[0] for s in st[:h]))) * (1 + 1e-12)   # the product formula
        for (y, yp) in E1 & E2: assert yp * Y2 > rho * Y1 * y
        if E1 | E2:
            m = min(hs[pr] for pr in E1 | E2) - 1; assert 2 * len(E1 | E2) <= Dsep(m)
        if E1 & E2:
            m = min(hs[pr] for pr in E1 & E2) - 1; assert 2 * len(E1 & E2) <= Dsep(m)
        tally['cases'] += 1; tally['pairs'] += len(E1 | E2); tally['both'] += len(E1 & E2)

def sec257():
    assert Fr(5, 2) ** 2 / 8 + Fr(5, 2) ** 4 / 64 == Fr(1425, 1024) and 1 / (1 + Fr(5, 2) + Fr(25, 4)) == Fr(4, 39)
    A, B = Fr(183, 40), Fr(177, 40); low = (A + B / 4 + 1 - Fr(8, 10) - Fr(5737883, 10 ** 6)) / 78
    assert Fr(1838, 10 ** 6) < low < Fr(1839, 10 ** 6)
    need = (Fr(1838, 10 ** 6) * Fr(39, 4)) ** 2 * 2 * Fr(1024, 1425); assert Fr(46154, 10 ** 8) < need < Fr(46155, 10 ** 8)
    assert (3 * 2 ** 18 + 1) // 2 == 393216 and Fr(104, 100) * (2 - Fr(1, 393216)) > Fr(207999, 10 ** 5)
    lows = []
    for r, c in ((Fr(104, 100), Fr(1176, 10 ** 4)), (Fr(207999, 10 ** 5), Fr(219, 100))):
        w = (r - 1) / (r + 1); lo = 6 * (w + w ** 3 / 3); assert c < lo and mp.mpf(lo.numerator) / lo.denominator < 3 * mp.log(mp.mpf(r.numerator) / r.denominator); lows.append(float(lo))
    tally = defaultdict(int)
    pops = ((20, 630), (19, 2400), (19, 3000), (20, 3000), (21, 4000), (22, 3000), (22, 4000), (23, 630), (18, 5000), (14, 1500), (33, 1800))
    for (t, X) in pops:
        for rho in (Fr(104, 100), Fr(101, 100)): prop258_population(t, X, rho, tally)
    say(f"25.7  1425/1024, 4/39, 0.001838 (from {float(low):.9f}) and 0.00046154 (from {float(need):.10f}); Y_2 >= 393216; "
        f"the two logarithm bounds {lows[0]:.5f} > 0.1176 and {lows[1]:.5f} > 2.19")
    assert tally['pairs'] > 100
    say(f"25.7  on {tally['cases']} real cases ({len(pops)} populations, rho = 1.04 and 1.01, two tests): D(n) is twice the number of pairs "
        f"of a list still separated at n and vanishes at t - 1; each factor of a product has at least P_i members ({tally['deficit']} "
        f"positive deficits); {tally['pairs']} pairs in the unions, each with ratio above rho, bounded by the product formula and counted "
        f"in D(n) until its first common label; {tally['both']} pairs in the intersections")

# =========================================================================================================
# Section 25.8: the quota and Theorem 25.9
# =========================================================================================================
def quota_model(X, rnd):
    """The weights of Section 2 on the ordinary cycle component with first-entry labels, at a fixed cutoff."""
    Y = (3 * X + 1) // 2; Z = 501 * Y // 500; q = Fr(17, 50); ent = {}
    for v in range(1, Z + 1):
        y, J, i = v, 0, 0
        while y not in (1, 2): J += y & 1; y = T(y); i += 1
        ent[v] = (y, i, J)
    G = {v for v in range(1, Y + 1) if v % 3 == 2}
    omega = lambda Bs: max(sum(1 for v in Bs if v in G) - q * len(Bs), 0) / (1 - q)
    f = {v: Fr(1 if v in G else 0) for v in range(1, Z + 1)}; prev = {v: (v,) for v in range(1, Z + 1)}
    final = defaultdict(list)
    for v in range(1, Z + 1): final[ent[v]].append(v)
    k = 0
    while True:
        k += 1; groups = defaultdict(list)
        for v in range(1, Z + 1): groups[(ent[v], lab(v, k))].append(v)
        for Bs in groups.values():
            parts = {prev[v] for v in Bs}; assert sum(len(pt) for pt in parts) == len(Bs)       # the partitions coarsen
            den = sum(omega(pt) for pt in parts); gam = omega(Bs) / den if den else Fr(1); assert 0 <= gam <= 1
            for v in Bs: f[v] *= gam
            assert sum(f[v] for v in Bs) == omega(Bs)
            tb = tuple(Bs)
            for v in Bs: prev[v] = tb
        if len(groups) == len(final): break
    assert {tuple(v) for v in final.values()} == set(prev.values())                             # the component partition, at the end
    src = defaultdict(list)
    for x in range(1, X + 1, 2): src[ent[x]].append(x)
    seen = set(); n = 0
    for lam, odd in src.items():
        mus = {ent[T(x)] for x in odd}; assert len(mus) == 1; mu = mus.pop(); assert mu not in seen; seen.add(mu)   # distinct sources, distinct groups
        Bs = final[mu]; fav = [v for v in Bs if v in G]; F = len(odd); U = len(Bs) - F
        assert sorted((2 * v - 1) // 3 for v in fav) == odd                                 # the favorable members come from this source
        assert sum(f[v] for v in Bs) == max(F - Fr(17, 33) * U, 0) and all(0 <= f[v] <= 1 for v in Bs) and all(f[v] == 0 for v in Bs if v not in G)
        sel = rnd.sample(fav, rnd.randint(0, len(fav))); assert sum(f[v] for v in sel) >= max(len(sel) - Fr(17, 33) * U, 0); n += 1
    return n, k

def sec258():
    # the integer inequality of Theorem 25.9, scaled by 235
    least = None; n = 0; tau = Fr(55, 47); Phi = lambda v: Fr(2, 5) * v * v + 9 * v; assert tau * Phi(1) - 9 == 2
    assert all(9 * m - m * m <= 20 for m in range(0, 200)) and 1 - Fr(17, 33) == Fr(16, 33) and 2 - 2 * Fr(17, 33) >= Fr(16, 33)
    for name in XI:
        for e in range(0, 26):
            for r in range(0, 11):
                for l in range(0, 11):
                    for g in range(0, 11):
                        nn = r + l + g; k = e + nn
                        for U in range(0, 8):
                            small = (g >= 1 and U <= 1) or (g >= 2 and U == 2)
                            dF = max(nn + U, 2 * r + Lstar(name, l) + g) if nn > 0 else 0
                            rhs = 110 * e * e + 2475 * e + 235 * (4 * r * r + dF * dF + ((1 if k == 1 else 2 if k == 2 else 0) if e == 0 else 0) + (20 if small else 0))
                            slack = rhs - 2115 * k; assert slack >= 0; least = slack if least is None else min(least, slack); n += 1
    assert least == 0
    # the two costs and the table
    rows = []; costs = []
    for (M, L, J, ceiling, t1, t2) in ((Fr(2), 8, 2, "4.793343", "0.00066", "0.000155"), (Fr(205, 100), 16, 4, "4.780023", "0.000021", "0.0000049")):
        cost = level_cost(tau, J, 4, Fr(2, 5), Fr(1002, 1000), Fr(94, 10)); assert Fr(ceiling) - Fr(1, 10 ** 6) < cost < Fr(ceiling)
        lower = ((Fr(2, 5) + 9 / M - Fr(ceiling)) / 22 - (RHO / L) ** 3 * geo(tau / 8, J)) / geo(tau, J)
        assert printed(lower, t1) and printed(Fr(16, 33) ** 2 * Fr(t1), t2) and Fr(t2) < Fr(16, 33) ** 2 * lower   # the last column follows from the printed third column
        rows.append(f"{float(lower):.4e}, {float(Fr(16, 33) ** 2 * lower):.4e}"); costs.append(cost)
    h = Fr(22, 10 ** 4); d1 = Fr(55, 10 ** 5); assert (h - d1) ** 2 / h == Fr(12375, 10 ** 7)
    say(f"25.8  the integer inequality of Theorem 25.9 in {n} cases: least slack 0; the two costs {float(costs[0]):.8f} < 4.793343 and "
        f"{float(costs[1]):.8f} < 4.780023; the table: " + "; ".join(rows) + "; (h - 0.00055)^2 / h = 0.0012375 at h = 0.0022")
    rnd = random.Random(258); res = [quota_model(X, rnd) for X in (400, 1200, 2000)]
    say(f"25.8  the weights of Section 2 on the ordinary cycle with first-entry labels, cutoffs 400, 1200, 2000: the partitions by label and "
        f"lambda_j coarsen to the partition by label (after {[r[1] for r in res]} steps); on {sum(r[0] for r in res)} source labels the "
        f"favorable members of the final group are the images of its odd members, the final weights sum to (F - 17U/33)_+, each is at "
        f"most one, and a selection of g of them carries at least (g - 17U/33)_+")

# =========================================================================================================
# Section 25.9: the two examples
# =========================================================================================================
def reduce_class(n, z, a, z0):
    """The complete class of (z, a) at time n when z = z0 + 3^a m: the integers 2^n m + u with u >= 1 in the class of (z0, a)."""
    m, rem = divmod(z - z0, 3 ** a); assert rem == 0 and m >= 1
    return 2 ** n * m, [u for u in range(1, (2 ** n * z0) // 3 ** a + 1) if lab(u, n) == (z0, a)]

def min_fraction(y, Dl, n):
    """the least favorable fraction of the cells of y from the second odd step on (cells: members congruent to y modulo 2^j)"""
    e = runs(word(y, n)); j = 2 + e[0] + e[1]; fr = []
    while True:
        cell = [x for x in Dl if (x - y) % 2 ** j == 0]; fr.append(Fr(sum(1 for x in cell if x % 3 == 2), len(cell)))
        if len(cell) == 1: break
        j += 1
    return min(fr)

def sec259():
    rnd = random.Random(259); n = 0
    while n < 400:                                                                            # the reduction, against inverse enumeration
        nn = rnd.randint(1, 13); a = rnd.randint(0, nn); z0 = rnd.randint(1, 60); m = rnd.choice((1, 2, 5, 64, 3 * 2 ** 7, 10 ** 6 + 1))
        small = complete_group(nn, z0, a)
        assert complete_group(nn, z0 + 3 ** a * m, a) == [2 ** nn * m + u for u in small] and all(u <= 2 ** nn * z0 // 3 ** a for u in small)
        n += bool(small)
    s = 2 ** 80; X = 500 + 2 ** 77 * s; Y = (3 * X + 1) // 2; assert Y == 3 * 2 ** 76 * s + 750
    xs = [2 ** 77 * s + r for r in (457, 459, 463, 471)]
    for x in xs:
        assert lab(x, 77) == (10 + 3 ** 45 * s, 45) and all(50 * lab(x, i)[0] > X for i in range(77)) and 50 * lab(x, 77)[0] <= X
        assert min(lab(x, i)[0] for i in range(78)) > 2 ** 71
    H, us = reduce_class(76, 10 + 3 ** 45 * s, 44, 10); assert H == 3 * 2 ** 76 * s
    lst = [H + u for u in us if H + u <= Y]; assert [y - H for y in lst] == [684, 685, 686, 689, 690, 691, 694, 695, 697, 706, 707]
    assert [y for y in lst if y % 3 == 2] == [T(x) for x in xs] and len(us) == len(lst)
    info = list_info(lst, 76); fr = []
    for x in xs:
        e, J, single, fail = info[T(x)]; assert single and fail["17/50"] is None and fail["3/8"] is None
        assert all(e[k] < PI(k) for k in range(J + 1)); fr.append(min_fraction(T(x), lst, 76))
    assert fr == [Fr(1, 2), Fr(1, 2), Fr(2, 3), Fr(1, 2)] and min(lab(y, i)[0] for y in lst for i in range(77)) > 2 ** 71
    say(f"25.9  the reduction of a complete class to a small endpoint agrees with inverse enumeration in {n} nonempty cases. First example: "
        f"the four integers reach 10 + 3^45 s at time 77 with 45 odd steps, first at most X/50 there; the complete image list through "
        f"Y is 3 * 2^76 s + (684, ..., 707), 11 members, as printed; the four images are its favorable members, singletons passing "
        f"both tests, least fractions 1/2, 1/2, 2/3, 1/2")
    X = 100 + 3 * 2 ** 55 * s; Y = (3 * X + 1) // 2; t = 56; labels = []; sizes = []
    for (r, h, b) in ((63, 56, 35), (71, 53, 33), (91, 47, 29), (95, 55, 34)):
        x = r + 2 ** h * 3 ** (35 - b) * s
        assert lab(x, h) == (46 + 3 ** 35 * s, b) and all(2 * lab(x, i)[0] > X for i in range(h)) and 2 * lab(x, h)[0] <= X
        assert x <= X and x % 2 == 1 and min(lab(x, i)[0] for i in range(t + 1)) > 2 ** 71
        z, a = lab(x, t); z0, a0 = lab(r, t); assert a0 == a and z > 2
        Hx, us = reduce_class(t, z, a, z0); members = [Hx + u for u in us if Hx + u <= X]; assert x in members and len(members) == len(us)
        labels.append((z, a)); sizes.append(len(members))
        y = T(x); y0, a1 = lab(T(r), t - 1); assert a1 == a - 1 and lab(y, t - 1) == (z, a - 1)
        Hy, vs = reduce_class(t - 1, z, a - 1, y0); lst = [Hy + v for v in vs if Hy + v <= Y]; assert y in lst and y % 3 == 2
        e, J, single, fail = list_info(lst, t - 1)[y]; assert single and fail["17/50"] is None and fail["3/8"] is None
    assert len(set(labels)) == 4 and sizes == [2, 1, 1, 2]
    say("25.9  second example: the four integers reach 46 + 3^35 s at their own times 56, 53, 47, 55 with 35, 33, 29, 34 odd steps, each "
        "first at most X/2 there; at t = 56 they lie in four labels of sizes 2, 1, 1, 2 through X; their images are singletons "
        "passing both tests; every input exceeds 2^71 in both examples")

if __name__ == "__main__":
    sec251(); sec252(); sec253(); sigma, kappa = sec254(); sec255(sigma); sec256(sigma); sec257(); sec258(); sec259()
    say("all checks passed")
