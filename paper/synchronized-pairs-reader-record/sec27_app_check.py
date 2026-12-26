#!/usr/bin/env python3
"""Sections 27 and 28 and Appendices A and B of "Synchronized pairs in the Collatz map" (version 1.0,
review candidate 3): an independent check of the statements and of every number quoted there.

Usage: python3 sec27_app_check.py        (about two minutes; needs numpy and mpmath)

Written from the text of the paper alone. The paper's own programs (check_windows.py and the others
named in Appendix B) were not read. The table of Appendix B.1 is checked in sec5_11_check.py.
"""
import sys, random, math, itertools
from fractions import Fraction as Fr
import numpy as np
import mpmath as mp

mp.mp.dps = 50
def say(*a): print(" ".join(str(x) for x in a), flush=True)
def T(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1

def path(x, n):
    """x_0, ..., x_n; the odd counts J_0, ..., J_n; Q_0, ..., Q_n."""
    xs = [x]; J = [0]
    for i in range(n): J.append(J[-1] + (xs[-1] & 1)); xs.append(T(xs[-1]))
    return xs, J, [Fr(2 ** i, 3 ** J[i]) for i in range(n + 1)]

def b_of(k, beta):
    """Largest number 3^k 2^a with a an integer, at most beta (beta a positive rational)."""
    num = 3 ** k * beta.denominator; den = beta.numerator            # need num / 2^m <= den, m minimal (m may be negative)
    m = num.bit_length() - den.bit_length() - 2
    le = lambda m: (num <= den << m) if m >= 0 else (num << -m) <= den
    while not le(m): m += 1
    assert not le(m - 1)
    return Fr(3 ** k, 2 ** m) if m >= 0 else Fr(3 ** k * 2 ** -m)

BETA = Fr(19, 10)
BLOCK = 53
def lag_of_block(K, beta=BETA):
    """The lag chosen in the block K, ..., K + 52: the one with the least b_k."""
    return min(range(K, K + BLOCK), key=lambda k: b_of(k, beta))

def lag_events(x, y, b, H, k, beta=BETA):
    """Weights of the three events of Theorem 27.1 and of the rest, with the list of intervals of the third event."""
    xs, J, Q = path(x, H); ys = path(y, H)[0]
    O = [i for i in range(b, H) if xs[i] & 1]
    S = sum((Q[i] for i in O), Fr(0)); ev = [Fr(0)] * 4; inter = []; who = {1: [], 2: [], 3: []}
    for idx, i in enumerate(O):
        if idx + k >= len(O): ev[1] += Q[i]; who[1].append(i); continue
        t = O[idx + k]
        assert J[t] - J[i] == k and Q[i] / Q[t] == Fr(3 ** k, 2 ** (t - i))                 # display (27.1)
        assert xs[t] * Q[t] >= xs[i] * Q[i]                                                  # x_t / x_i >= Z
        if any((xs[s] ^ ys[s]) & 1 for s in range(i, t + 1)): ev[2] += Q[i]; who[2].append(i); continue
        assert ys[t] * 2 ** (t - i) >= ys[i] * 3 ** k                                        # the same bound for y
        if xs[t] * beta.denominator > beta.numerator * xs[i] and ys[t] * beta.denominator > beta.numerator * ys[i]:
            ev[3] += Q[i]; inter.append((i, t)); who[3].append(i); continue
        ev[0] += Q[i]
        assert Fr(3 ** k, 2 ** (t - i)) <= b_of(k, beta)                                     # outside the events the multiplier is at most b_k
    A = lambda n: Q[n] * xs[n] - x
    assert S == 3 * (A(H) - A(b))
    return S, ev, inter, who, O, (xs, ys, Q)

def disjoint(inter):
    """Greedy choice by earliest right endpoint: the chosen points, a largest family of disjoint intervals."""
    left = sorted(inter, key=lambda it: it[1]); pts = []
    while left:
        e = left[0][1]; pts.append(e); left = [it for it in left if not (it[0] <= e <= it[1])]
    return pts

def combo(inter, who, O, xs, ys, b, H, k):
    """The counting steps in the proof of Corollary 27.2 on one pair: (disagreements, disjoint intervals, largest cover)."""
    m0 = sum(1 for i in range(b, H) if (xs[i] ^ ys[i]) & 1)
    pts = disjoint(inter)
    assert all(any(i <= e <= t for e in pts) for i, t in inter)                              # every interval of the third event holds a chosen point
    chosen = [next(it for it in inter if it[1] == e) for e in pts]                           # the intervals whose endpoints were chosen are disjoint
    assert all(a[1] < c[0] or c[1] < a[0] for a, c in itertools.combinations(chosen, 2))
    assert len(who[1]) <= k                                                                  # at most k indices lack a target
    cover = [0] * (H + 1)
    for idx, i in enumerate(O):
        if idx + k < len(O):
            for tau in range(i, O[idx + k] + 1): cover[tau] += 1
    assert max(cover) <= k + 1                                                               # a time lies in at most k + 1 candidate intervals
    assert len(who[1]) + len(who[2]) + len(who[3]) <= k + (k + 1) * (m0 + len(pts))          # at most s initial times
    return m0, len(pts), max(cover), len(who[1]) + len(who[2]) + len(who[3]) == k + (k + 1) * (m0 + len(pts))

def from_word(word):
    """The least nonnegative integer whose first parities are the given word."""
    B = 0; M = 1; a = 0; o = 0                                                               # T^i (B + M u) = a + 3^o u
    for w in word:
        if (a & 1) != w: B += M; a += 3 ** o
        M *= 2; a = T(a); o += w
    return B

def meeting(x, y, cap=400):
    xs, J, _ = path(x, cap); ys, Jy, _ = path(y, cap)
    for h in range(cap + 1):
        if xs[h] == ys[h] and J[h] == Jy[h]: return h
    return None

# ---------------------------------------------------------------- Section 27

def sec27(quick):
    say("Section 27")
    # Section 27.1
    assert path(27, 7)[0] == [27, 41, 62, 31, 47, 71, 107, 161] and [v & 1 for v in path(27, 7)[0][:7]] == [1, 1, 0, 1, 1, 1, 1]
    odd_after = [i for i in range(1, 8) if path(27, 7)[0][i] & 1]
    assert odd_after[2] == 4 and path(27, 7)[0][4] == 47                                     # third odd value after 27 is 47, four steps on
    # Theorem 27.1: the constants
    assert 2 ** 84 < 3 ** 53 and 3 ** 530000 < 2 ** 840031                                   # 0 < delta < 0.0031
    al = mp.log(3) / mp.log(2); delta = 53 * al - 84
    assert 0 < delta < mp.mpf("0.0031") and math.gcd(84, 53) == 1 and Fr(1, 53) + Fr(31, 10000) < Fr(22, 1000)
    assert 2 ** 22 * 950 ** 1000 < 965 ** 1000                                               # 0.95 * 2^0.022 < 0.965
    bound = mp.mpf("0.95") * mp.mpf(2) ** mp.mpf("0.022")
    for k in range(1, 400):
        f = mp.frac(mp.log(BETA.numerator, 2) - mp.log(BETA.denominator, 2) - k * al)
        assert abs(mp.mpf(b_of(k, BETA).numerator) / b_of(k, BETA).denominator - mp.mpf("1.9") * mp.mpf(2) ** (-f)) < mp.mpf(10) ** -40
    bk = [None] + [b_of(k, BETA) for k in range(1, (3000 if quick else 20000) + BLOCK)]
    worst = Fr(0); nblock = 0
    mins = []
    from collections import deque
    dq = deque()                                                                             # sliding minimum over blocks of 53
    for k in range(1, len(bk)):
        while dq and bk[dq[-1]] >= bk[k]: dq.pop()
        dq.append(k)
        if dq[0] <= k - BLOCK: dq.popleft()
        if k >= BLOCK:
            m = bk[dq[0]]; nblock += 1; worst = max(worst, m)
            assert m < Fr(965, 1000) and 1 - m > Fr(35, 1000)
    assert mp.mpf(worst.numerator) / worst.denominator <= bound
    assert lag_of_block(1) == 17 and b_of(17, BETA) == Fr(129140163, 134217728) == Fr(3 ** 17, 2 ** 27)
    # blocks of 52 are not enough: some block of 52 consecutive lags has every b_k above 0.965
    bad52 = next(K for K in range(1, 3000) if min(bk[K:K + 52]) >= Fr(965, 1000))
    say(f"  delta = 53 log2(3) - 84 = {mp.nstr(delta, 8)}; in each of the {nblock} blocks of 53 lags up to {len(bk) - 1} the least b_k(1.9) is below 0.965 (largest {float(worst):.6f}; bound 0.95 * 2^0.022 = {mp.nstr(bound, 7)}); block from 1: k = 17, b_k = 3^17 / 2^27 = {float(bk[17]):.6f}")
    say(f"  a block of 52 lags does not suffice: from {bad52} on, 52 consecutive lags all have b_k >= 0.965")
    # Theorem 27.1 on pairs of real trajectories
    rng = random.Random(27); npair = 0; least = Fr(1); closest = Fr(1); cnt = [0, 0, 0, 0]; tal = {"int": 0, "P": 0, "cover": 0, "tight": 0}
    lags = {K: lag_of_block(K) for K in (1, 54, 107, 300)}
    def one(x, y, b, H, K):
        nonlocal npair, least, closest
        k = lags[K]; S, ev, inter, who, O, _ = lag_events(x, y, b, H, k)
        if S == 0: return
        three = (ev[1] + ev[2] + ev[3]) / S
        assert ev[0] <= b_of(k, BETA) * S and three > Fr(35, 1000) and sum(ev) == S
        npair += 1; least = min(least, three); closest = min(closest, b_of(k, BETA) - ev[0] / S)
        m0, P, cov, tight = combo(inter, who, O, _[0], _[1], b, H, k)
        tal["int"] += len(inter); tal["P"] = max(tal["P"], P); tal["cover"] += cov == k + 1; tal["tight"] += tight
        for e in (1, 2, 3): cnt[e] += ev[e] > 0
        cnt[0] += ev[0] > 0
    for _ in range(300 if quick else 1500):
        x = rng.randrange(1, 10 ** 6); H = rng.randrange(20, 260); b = rng.randrange(0, H // 2)
        L = rng.choice([0, 0, 8, 20, 60, 300]); y = x + rng.randrange(1, 1000) * 2 ** L if L else rng.randrange(1, 10 ** 6)
        one(x, y, b, H, rng.choice([1, 1, 54, 107, 300]))
    for x in (1, 2, 27, 2 ** 40 - 1, 2 ** 200 - 1):                                          # the cycle, and long rises
        for H in (60, 180, 400): one(x, x + 2 ** 420, 0, H, 1); one(x, x + 2 ** 420, 0, H, 54)
    for m in range(30, 90):                                                                  # a rise of m odd steps, observed exactly that long
        one(3 * 2 ** m - 1, 3 * 2 ** m - 1 + 2 ** (m + 40), 0, m, 1)
    assert tal["int"] > 1000 and tal["P"] >= 4 and tal["tight"] >= 1 and tal["cover"] >= 100
    say(f"  Theorem 27.1 on {npair} pairs of trajectories: the three events always have combined weight above 0.035 (least {float(least):.4f}); the rest is at most b_k; events seen in {cnt[1]}, {cnt[2]}, {cnt[3]} cases, a remainder in {cnt[0]}")
    say(f"  the counting steps of Corollary 27.2 on the same pairs: {tal['int']} intervals of the third event, up to {tal['P']} disjoint ones; a time lies in at most k + 1 candidate intervals (reached in {tal['cover']} pairs); the count of initial times equals s in {tal['tight']} cases and never exceeds it")
    # a pair that nearly attains the bound: the periodic word with 17 odd steps in every 27
    PER = 27; per = [1 if ((jj + 1) * 17) // PER > (jj * 17) // PER else 0 for jj in range(PER)]; assert sum(per) == 17
    mper = 60 if quick else 150; n = PER * mper
    x = from_word(per * mper) + 2 ** n; y = x + 2 ** (n + 2)
    S, ev, inter, who, O, (xs, ys, Q) = lag_events(x, y, 0, n, 17)
    Zp = Fr(3 ** 17, 2 ** PER); three = (ev[1] + ev[2] + ev[3]) / S
    assert [v & 1 for v in xs[:n]] == per * mper and ev[2] == ev[3] == 0 and three == (1 - Zp) / (1 - Zp ** mper)
    assert Fr(35, 1000) < 1 - Zp < three and (quick or three < Fr(38, 1000))
    say(f"  a pair with the periodic word of 17 odd steps in 27, repeated {mper} times: every multiplier is 3^17 / 2^27, there is no joint growth, and the three events have weight {float(three):.5f} = (1 - b_17) / (1 - b_17^{mper}), against 1 - b_17 = {float(1 - Zp):.5f}")
    # the example after the theorem
    x, y, H, k = 1, 1 + 2 ** 180, 180, 17
    S, ev, inter, who, O, (xs, ys, Q) = lag_events(x, y, 0, H, k)
    assert all((xs[i] ^ ys[i]) & 1 == 0 for i in range(180)) and (xs[180] ^ ys[180]) & 1 == 1
    assert len(O) == 90 and all(Q[O[m + 1]] == Q[O[m]] * Fr(4, 3) for m in range(89)) and set(xs) == {1, 2}
    frac = (Fr(4, 3) ** 90 - Fr(4, 3) ** 73) / (Fr(4, 3) ** 90 - 1)
    assert ev[1] / S == frac and Fr(992, 1000) < frac < Fr(993, 1000) and ev[2] == ev[3] == 0 and who[1] == O[-17:]
    # with the lag k = 1 in place of the chosen one the conclusion fails
    S1, ev1, _, _, _, _ = lag_events(2 ** 60 - 1, 2 ** 60 - 1 + 2 ** 90, 0, 50, 1)
    assert (ev1[1] + ev1[2] + ev1[3]) / S1 < Fr(1, 10 ** 8) and b_of(1, BETA) == Fr(3, 2)
    say(f"  x = 1, y = 1 + 2^180, H = 180: 90 odd inputs with weights in ratio 4/3; the last 17 carry {float(frac):.5f} > 0.992, all of it the first event; with the lag 1 the three events of the pair 2^60 - 1, 2^60 - 1 + 2^90 have weight {float((ev1[1] + ev1[2] + ev1[3]) / S1):.1e}")
    # Corollary 27.2: the steps of the proof on synchronizing pairs
    k = 17; npairs = nint = 0; maxs = 0
    cand = []
    lim = 700 if quick else 2000
    by = {}
    for v in range(3, lim):
        xs, J, _ = path(v, 60)
        by.setdefault((xs[60], J[60]), []).append(v)
    for mem in by.values():
        for a in range(len(mem)):
            for c in range(a + 1, min(len(mem), a + 4)): cand.append((mem[a], mem[c]))
    for x0, y0 in cand:
        D = abs(x0 - y0); h = meeting(x0, y0, 60); assert h is not None and h >= 1
        xa, Ja, Qa = path(x0, h); ya, Jb, Qb = path(y0, h)
        Ax = [Qa[i] * xa[i] - x0 for i in range(h + 1)]; Ay = [Qb[i] * ya[i] - y0 for i in range(h + 1)]
        assert max(Ax[h], Ay[h]) >= D and abs(Ax[h] - Ay[h]) == D                            # the gap identity of Section 3: one correction reaches the gap by the meeting
        H = next(i for i in range(h + 1) if Ax[i] >= D or Ay[i] >= D)
        x, y = (x0, y0) if Ax[H] >= D else (y0, x0)
        S, ev, inter, who, O, (xs, ys, Q) = lag_events(x, y, 0, H, k)
        assert S > Fr(9, 4) * D and all(Q[i] * xs[i] <= 2 * max(x, y) for i in range(H))
        m0, P, cov, tight = combo(inter, who, O, xs, ys, 0, H, k)
        assert ev[1] + ev[2] + ev[3] >= (1 - b_of(k, BETA)) * S
        npairs += 1; nint += len(inter); maxs = max(maxs, len(who[1]) + len(who[2]) + len(who[3]))
    tot = mp.mpf(0)
    for s in range(1, 4000):
        tot += mp.mpf(s) ** (-mp.mpf(1) / 3)
        assert tot <= mp.mpf(3) / 2 * mp.mpf(s) ** (mp.mpf(2) / 3)
    # the sorted bound: a set with at most (V / B)^3 elements through V, occurrences with multiplicity at most nu
    nsort = 0
    for _ in range(100 if quick else 400):
        Bv = rng.randrange(1, 50); nu = rng.randrange(1, 6); elems = []; e = 0
        for n_ in range(1, 60):
            e = max(e + 1, Bv) + rng.randrange(0, 3)
            while e ** 3 < n_ * Bv ** 3: e += 1
            elems.append(e)
        assert all(sum(1 for e in elems if e <= V) * Bv ** 3 <= V ** 3 for V in range(1, elems[-1] + 2))   # display (27.2) with C = (X / B)^3
        occ = sorted(e for e in elems if rng.random() < 0.6 for _ in range(rng.randrange(1, nu + 1)))
        for jj, v in enumerate(occ, 1): assert v >= Bv and v ** 3 * nu >= jj * Bv ** 3                 # the j-th smallest is at least B max(1, (j / nu)^(1/3))
        sv = len(occ); tot_w = sum(Fr(Bv, v) for v in occ)
        assert tot_w <= sv and float(tot_w) <= 1.5 * nu ** (1 / 3) * sv ** (2 / 3) + 1e-9; nsort += 1
    say(f"  the sorted bound behind (27.3) on {nsort} random sets obeying (27.2): the j-th smallest of s occurrences is at least B max(1, (j / nu)^(1/3)), and the weights add up to at most 2 C^(1/3) min(s, (3/2) nu^(1/3) s^(2/3))")
    say(f"  Corollary 27.2, on {npairs} synchronizing pairs below {lim}: one correction reaches the gap by the meeting, S > 9 Delta / 4, Q_i x_i <= 2X before H, and the same counting steps (up to {maxs} initial times; {nint} intervals of the third event)")
    # the example of Corollary 27.2
    def required(Delta, C, nu, m0, K):
        k = lag_of_block(K); Ds = (1 - b_of(k, BETA)) * Delta; p = 0
        ok = lambda p: (lambda s: C * s ** 3 > (9 * Ds / 8) ** 3 and C * nu * s ** 2 > (3 * Ds / 4) ** 3)(k + (k + 1) * (m0 + p))
        while not ok(p): p += 1
        return k, p, ok
    k, p, ok = required(10 ** 10, 10 ** 18, 1, 30, 1)
    assert (k, p) == (17, 235) and not ok(234) and ok(235)
    s234 = 17 + 18 * (30 + 234); Ds = (1 - b_of(17, BETA)) * 10 ** 10
    assert 10 ** 18 * s234 ** 3 > (9 * Ds / 8) ** 3 and not 10 ** 18 * s234 ** 2 > (3 * Ds / 4) ** 3
    assert 10 ** 18 * 426 ** 3 > (9 * Ds / 8) ** 3 and not 10 ** 18 * 425 ** 3 > (9 * Ds / 8) ** 3 and int(9 * Ds / 8 / 10 ** 6) + 1 == 426
    say(f"  example (10^10, 10^18, 1, 30, 1): k = 17, D_* = {float(Ds):.6e}; with 234 intervals s = {s234} and the second inequality fails ({s234 ** 2} against {float((3 * Ds / 4) ** 3 / 10 ** 18):.1f}); with 235 both hold; the first alone would need s >= {int(9 * Ds / 8 / 10 ** 6) + 1}")
    # Corollary 27.3: the arithmetic and the nesting of lags
    assert 1 - bound > mp.mpf("0.035") and Fr(35 - 10, 990) > Fr(25, 1000) and all(2 ** (j + 1) > 2 ** j + 52 for j in range(6, 200))
    nnest = 0
    lagsj = [lag_of_block(2 ** j) for j in range(6, 9)]; kstar = max(lagsj)
    assert lagsj == [111, 164, 270]
    for _ in range(40 if quick else 200):
        x = rng.randrange(10 ** 9, 10 ** 12) | 1; y = x + rng.randrange(1, 10 ** 6) * 2 ** rng.choice([200, 500, 900]); H = rng.randrange(700, 1500)
        xs, J, Q = path(x, H); ys = path(y, H)[0]; O = [i for i in range(H) if xs[i] & 1]
        for idx, i in enumerate(O):
            if idx + kstar < len(O) and all((xs[s] ^ ys[s]) & 1 == 0 for s in range(i, O[idx + kstar] + 1)):
                for kk in lagsj:
                    t = O[idx + kk]; assert t <= O[idx + kstar]; nnest += 1
    say(f"  Corollary 27.3: 1 - 0.95 * 2^0.022 = {mp.nstr(1 - bound, 6)} > 0.035 and (0.035 - 0.01) / 0.99 = {float(Fr(25, 990)):.5f} > 0.025; blocks from 2^6, 2^7, 2^8 give the lags {lagsj}; a time kept for the largest lag has target and equal parities for the shorter ones ({nnest} cases)")

# ---------------------------------------------------------------- Section 28

def sec28(quick):
    say("Section 28")
    # Section 28.3: the abstract list attains equality in display (3.2)
    for k in (2, 3, 7, 40, 500):
        pairs = [(i, j) for i in range(1, k + 1) for j in range(1, k + 1)]
        by = {}
        for i, j in pairs: by.setdefault(min(i, j), []).append(j - i)                       # displacement (y - x) / 3 with a_i = a_1 + 3 (i - 1)
        assert all(sorted(d) == list(range(-(k - i), k - i + 1)) for i, d in by.items())      # uniform on 0, +-1, ..., +-(k - i)
        muP = {i: mp.mpf(len(d)) / k ** 2 for i, d in by.items()}
        lhs = sum(muP[i] * mp.log(2 * (k - i) + 1) for i in by)                               # mean logarithm of the alphabet = conditional entropy
        KE = sum(muP[i] * mp.log(muP[i] * k) for i in by)                                     # relative entropy against the uniform law on N = k symbols
        assert abs(lhs - (mp.log(k) + KE)) < mp.mpf(10) ** -40                                # log(rho M) = log(k^2 / k), L_E = 0, remainder 0
    say("  Section 28.3: for the list a_i = a_1 + 3(i - 1) the displacement given the smaller index i is uniform on 2(k - i) + 1 values and display (3.2) holds with remainder zero (k = 2, 3, 7, 40, 500)")
    say("  Section 28.1 quotes the first row of Proposition 26.8 correctly: D = 4, A = 24, r = 5 and 0.0002114 (checked in sec26_check.py)")

# ---------------------------------------------------------------- Appendix A

ROWS = [("0.840", 1, "1.00994", "0.745", "1.380", "1.7876"), ("0.840", 2, "1.01136", "0.662", "1.146", "1.7876"),
        ("0.840", 3, "1.01349", "0.555", "1.062", "1.7876"), ("0.840", 4, "1.01848", "0.367", "1.019", "1.7876"),
        ("0.866", 1, "1.00923", "0.790", "1.370", "1.8201"), ("0.866", 2, "1.00994", "0.745", "1.142", "1.8201"),
        ("0.866", 3, "1.01136", "0.662", "1.072", "1.8201"), ("0.866", 4, "1.01491", "0.493", "1.039", "1.8201"),
        ("0.880", 1, "1.00852", "0.838", "1.311", "1.8379"), ("0.880", 2, "1.00923", "0.790", "1.135", "1.8379"),
        ("0.880", 3, "1.00994", "0.745", "1.068", "1.8379"), ("0.880", 4, "1.01207", "0.624", "1.041", "1.8379")]
HS = {"0.840": ("0.48", "0.76", "0.92", "0.99"), "0.866": ("0.43", "0.70", "0.86", "0.95"), "0.880": ("0.40", "0.66", "0.82", "0.93")}
PRINTED = {"0.840": ("0.139", "0.019", None), "0.866": ("0.181", "0.070", "0.015"), "0.880": ("0.209", "0.104", "0.042")}
LO, HI = -480, 1019

def propose(v, c, y, L, j):
    """The iteration described after display (A.2), in floating point; returns the stabilized vector on [LO, HI]."""
    n = HI - LO + 1; off = 53
    U = np.ones(n + 53 + 32); r = np.arange(LO, HI + 1)
    p = np.where((r >= -2) & (r <= 53 * j), y, c)
    a = v ** -53 / (L - 0.00005); bb = p * v ** 31 / (L - 0.00005); g = v / 1.499
    for it in range(1, 2000001):
        new = np.maximum(1.0, np.maximum(g * U[off + 1:off + n + 1], a * U[off - 53:off - 53 + n] + bb * U[off + 31:off + 31 + n]))
        d = float(np.max(new - U[off:off + n])); U[off:off + n] = new
        if d <= 1e-14: return U[off:off + n].copy(), it
    raise AssertionError("the iteration did not stabilize")

def verify_row(v, c, y, L, j, U, Qc=Fr(3, 2)):
    """Display (A.2) divided by v^r, in rational arithmetic, for every integer r."""
    g = lambda r: U.get(r, Fr(1)); vm = 1 / v ** 53; vp = v ** 31; slack = None
    assert all(u >= 1 for u in U.values()) and all(LO <= r <= HI for r in U)
    for r in range(-511, 1073):
        p = y if -2 <= r <= 53 * j else c
        assert v * g(r + 1) <= Qc * g(r), ("first", r)
        s = L * g(r) - vm * g(r - 53) - p * vp * g(r + 31)
        assert s >= 0, ("second", r)
        slack = s if slack is None else min(slack, s)
    assert v <= Qc and vm + c * vp <= L                                                       # every other r: U and its shifts are one and p = c
    return slack

def word_sum(v, c, y, L, j, U, r0, n, dl):
    """Sum over all parity words of length n of (modified weight) * F(terminal r), divided by L^n F(r0); floating point."""
    F = lambda r: float(v) ** r * float(U.get(r, 1)); G = {0: 1.0}
    for m in range(n):
        G2 = {}
        for o, w in G.items():
            e = m - o; r = r0 + 31 * o - 53 * e + int(dl * o)
            G2[o] = G2.get(o, 0.0) + w / float(L)                                              # an even step
            p = float(y) if -2 <= r <= 53 * j else float(c)
            if int(dl * (o + 1)) - int(dl * o) == 1: p /= 1.5                                  # the increase is 32
            G2[o + 1] = G2.get(o + 1, 0.0) + w * p / float(L)
        G = G2
    return sum(w * F(r0 + 31 * o - 53 * (n - o) + int(dl * o)) for o, w in G.items()) / F(r0)

def appendix_a(quick):
    say("Appendix A")
    ln2 = mp.log(2); al = mp.log(3) / ln2
    # Theorem A.1
    assert 1 - mp.mpf(5) / 4 / (2 * ln2) > mp.mpf("0.098")
    for beta in (Fr(5, 4), Fr(2), Fr(3), Fr(4), Fr(19, 10)):
        K = 400000; ks = np.arange(K, dtype=np.float64)
        avg = float(np.mean(2.0 ** -np.mod(math.log2(float(beta)) - ks * float(al), 1.0))) * float(beta)
        assert abs(avg - float(beta) / (2 * math.log(2))) < 1e-4 * float(beta)
        for k in range(60):                                                                   # the formula for b_k against its definition
            assert abs(float(b_of(k, beta)) - float(beta) * 2.0 ** -((math.log2(float(beta)) - k * float(al)) % 1.0)) < 1e-9
        for k in (0, 1, 5, 17, 40):                                                           # W(Z) = 2^min(a, D_0) for Z = b_k / 2^a
            bk = b_of(k, beta); assert beta / 2 < bk <= beta
            for D0 in range(0, 6):
                for a in range(0, 9):
                    Z = bk / 2 ** a
                    W = 2 ** D0 * (Z <= beta) - sum(2 ** (jj - 1) * (beta / 2 ** jj < Z <= beta) for jj in range(1, D0 + 1))
                    assert W == 2 ** min(a, D0)
    nsum = 0
    rng = random.Random(1)
    for _ in range(200):                                                                      # the sum of q over all times against the sum over odd times
        x = rng.randrange(3, 10 ** 9); H = rng.randrange(5, 300); b = rng.randrange(0, H)
        xs, J, Q = path(x, H); S = sum((Q[i] for i in range(b, H) if xs[i] & 1), Fr(0))
        assert sum(Q[b:H + 1], Fr(0)) <= 2 * S + 2 * Q[H] and Q[H] <= 2 * Q[H - 1]; nsum += 1
        for i in range(H): assert Q[i + 1] * xs[i + 1] == Q[i] * xs[i] * (1 + Fr(1, 3 * xs[i]) if xs[i] & 1 else 1)
    say(f"  Theorem A.1: 1 - (5/4) / (2 ln 2) = {mp.nstr(1 - mp.mpf(5) / 4 / (2 * ln2), 6)} > 0.098; the average of b_k is beta / (2 ln 2) for five values of beta; W(b_k / 2^a) = 2^min(a, D_0); the sum of q over all times is at most 2S + 2 q_H ({nsum} cases)")
    # Theorem A.2: the table of lower bounds from display (A.1)
    lo2, hi2 = Fr(14426950, 10 ** 7), Fr(14426951, 10 ** 7)                                   # 1 / ln 2
    assert mp.mpf(lo2.numerator) / lo2.denominator < 1 / ln2 < mp.mpf(hi2.numerator) / hi2.denominator
    vals = []
    for z, hs in HS.items():
        h = [Fr(s) for s in hs]
        for col, (beta, D0) in enumerate(((2, 2), (3, 3), (4, 4))):
            top = 1 + sum(2 ** (jj - 1) * (1 - h[jj - 1]) for jj in range(1, D0 + 1))
            lo = (top - Fr(beta, 2) * hi2) / 2 ** D0; hi = (top - Fr(beta, 2) * lo2) / 2 ** D0
            pr = PRINTED[z][col]
            if pr is None: assert hi < 0
            else: assert Fr(pr) < lo and hi < Fr(pr) + Fr(1, 1000)                              # the printed value is the bound cut after three digits
            vals.append(float(lo))
    say("  Theorem A.2, lower bounds from (A.1) with D_0 = 2, 3, 4: " + ", ".join(f"{x:.4f}" for x in vals) + " (the blank entry is negative)")
    # the twelve rows
    dl = 53 * (al - 1) - 31
    assert 0 < dl < mp.mpf("0.0031") and abs(dl - (53 * al - 84)) < mp.mpf(10) ** -40    # the same delta as in Theorem 27.1
    for _ in range(3000):                                                                     # the integer part of 53 log2(Z / A) is r or r + 1
        A = mp.mpf(2) ** mp.mpf(rng.uniform(-30, 30)); o = rng.randrange(0, 400); e = rng.randrange(0, 400)
        r0 = int(mp.floor(53 * mp.log(1 / A, 2))); r = r0 + 31 * o - 53 * e + int(mp.floor(dl * o))
        ip = int(mp.floor(53 * (o * al - (o + e) - mp.log(A, 2))))
        assert ip in (r, r + 1) and int(mp.floor(dl * (o + 1))) - int(mp.floor(dl * o)) in (0, 1)
    thetas = []
    for zi, (z, j, v, c, y, L) in enumerate(ROWS):
        zf, vf, cf, yf, Lf = Fr(z), Fr(v), Fr(c), Fr(y), Fr(L); h = Fr(HS[z][j - 1])
        e1 = int(h * 100); assert yf ** e1 * cf ** (100 - e1) > 1                              # y^h c^(1 - h) > 1
        assert Lf ** 10000 * Fr(3, 2) ** 31 < 2 ** int(zf * 10000)                              # L^10000 Q^31 < 2^(10000 z)
        Uf, its = propose(float(vf), float(cf), float(yf), float(Lf), j)
        U = {LO + i: Fr(round(u * 10 ** 10), 10 ** 10) for i, u in enumerate(Uf)}
        slack = verify_row(vf, cf, yf, Lf, j, U)
        supp = [r for r, u in U.items() if u > 1]
        assert -250 <= min(supp) and max(supp) <= 312 and max(U.values()) < 42 and 4000 < its < 14000   # well inside [-480, 1019]
        ROWDATA[(z, j)] = (vf, cf, yf, Lf, U)
        ws = max(word_sum(vf, cf, yf, Lf, j, U, r0, n, float(dl)) for r0 in (-40, 0, 17, 53 * j, 300) for n in (1, 2, 7, 60, 250))
        assert ws <= 1 + 1e-9
        say(f"  row z = {z}, j = {j}: U found after {its} sweeps, at most {float(max(U.values())):.4f}, above one for r from {min(supp)} to {max(supp)} ({len(supp)} values); both rows of (A.2) hold for every r (least slack {float(slack):.2e}); y^h c^(1-h) = {float(yf) ** float(h) * float(cf) ** (1 - float(h)):.5f}; log2(L Q^0.0031) = {float(mp.log(mp.mpf(Lf.numerator) / Lf.denominator, 2) + mp.mpf('0.0031') * mp.log(1.5, 2)):.6f} < {z}; word sums at most {ws:.6f} of L^n F(r_0)")
    # the induction on words, exactly, for short words
    vf, cf, yf, Lf, U = ROWDATA[("0.840", 1)]
    F = lambda r: vf ** r * U.get(r, Fr(1)); dlf = float(dl)
    for r0 in (-3, 0, 20):
        for n in (1, 2, 3, 6, 9):
            tot = Fr(0)
            for w in itertools.product((0, 1), repeat=n):
                o = e = 0; wt = Fr(1)
                for bit in w:
                    r = r0 + 31 * o - 53 * e + int(dlf * o)
                    if bit:
                        wt *= (yf if -2 <= r <= 53 else cf)
                        if int(dlf * (o + 1)) - int(dlf * o) == 1: wt /= Fr(3, 2)
                        o += 1
                    else: e += 1
                tot += wt * F(r0 + 31 * o - 53 * e + int(dlf * o))
            assert tot <= Lf ** n * F(r0)
    # display (A.3)
    for z in ("0.840", "0.866", "0.880"):
        zf = float(Fr(z)); th = 2 * zf / (3 - zf); ratios = []
        for lb in (20, 60, 200, 1000):                                                        # V = 2^(lb + jj), B = 2^lb, in base-two exponents
            ratios.append(sum(2.0 ** (min(3 * (jj + 1), zf * (lb + jj)) - (lb + jj) - (th - 1) * lb) for jj in range(0, 6000)))
        assert 1 < min(ratios) and max(ratios) < 40
        RAT.append((z, ratios))
        thetas.append(th)
    say(f"  display (A.3): theta = 2z / (3 - z) = {', '.join(f'{t:.4f}' for t in thetas)}; the sum over heights divided by B^(theta - 1) is " + "; ".join(", ".join(f"{x:.2f}" for x in r) for z, r in RAT) + " for B = 2^20, 2^60, 2^200, 2^1000")

ROWDATA = {}
RAT = []

# ---------------------------------------------------------------- Appendix B

def appendix_b(quick):
    say("Appendix B")
    for x in (Fr(1), Fr(3, 2), Fr(2), Fr(3), Fr(10), Fr(1000)):
        z = (x - 1) / (x + 1); zz = mp.mpf(z.numerator) / z.denominator; xx = mp.mpf(x.numerator) / x.denominator
        for k in (1, 2, 5, 20):
            part = 2 * mp.fsum(zz ** (2 * jj + 1) / (2 * jj + 1) for jj in range(k)); R = mp.log(xx) - part
            assert -mp.mpf(10) ** -45 <= R <= 2 * zz ** (2 * k + 1) / ((2 * k + 1) * (1 - zz ** 2)) + mp.mpf(10) ** -45
    assert 4 ** 3 // 2 == 32 and 81 ** 3 // 69 == 7702 and 110 ** 3 // 11 == 121000 and 199 ** 3 // 28 == 281449
    say("  the remainder bound for the logarithm series holds (six arguments, four lengths); the four search ranges of the table are floor(V^3 / C(V)); the table itself is checked in sec5_11_check.py")

if __name__ == "__main__":
    quick = len(sys.argv) > 1 and sys.argv[1] == "quick"
    sec27(quick); sec28(quick); appendix_a(quick); appendix_b(quick)
    say("all checks passed")
