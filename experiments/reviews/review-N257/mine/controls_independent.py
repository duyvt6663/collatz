#!/usr/bin/env python3
"""Independent check of N257 section 6 (W179 controls) and of identity (4)/(5).
Independent of the author's lifting: seeds come from the inverse affine map mod 2^N.
Usage: python3 controls_independent.py
"""
from fractions import Fraction as Q
from itertools import product
from decimal import Decimal, getcontext
getcontext().prec = 120

def word(bits):
    w = [1, 1]
    for b in bits:
        w += [b, 1 - b, 1]
    return w

def seed(w, sign):
    # x with prescribed parities: y_N = (3^S x + c)/2^N, so x = -c * 3^{-S} mod 2^N.
    # Here c is accumulated as the integer numerator of the affine map; parity check below.
    N = len(w)
    a, c, den = 1, 0, 1           # y_j = (a x + c)/den, den = 2^j
    for b in w:
        if b: a, c = 3 * a, 3 * c + sign * den
        den *= 2
    M = 1 << N
    r = (-c * pow(a, -1, M)) % M
    return M + r                  # the representative in [2^N, 2^(N+1)), as in W179

def traj(x, w, sign):
    ys = [x]
    for b in w:
        y = ys[-1]
        assert y % 2 == b, "parity mismatch"
        ys.append((3 * y + sign) // 2 if b else y // 2)
    return ys

def ln3(v):
    return Decimal(v).ln() / Decimal(3).ln()

res = {}
for sign in (1, -1):
    pos = neg = zero = cfg_bad = wsign_bad = 0
    ex_min = ex_max = None
    seeds = set()
    for mid in product(range(2), repeat=8):
        bits = (0,) + mid + (0,)
        w = word(bits)
        x = seed(w, sign)
        seeds.add(x)
        ys = traj(x, w, sign)
        S = [0]
        for b in w:
            S.append(S[-1] + b)
        # W_j = y_j / m_j with m_j = 3^{S_j}/2^j : W_j = x + sign*sum_{i<j odd} 1/(3 m_i)
        W = [Q(x)]
        for i, b in enumerate(w):
            W.append(W[-1] + (Q(sign, 3) * Q(2**i, 3**S[i]) if b else 0))
        assert all(W[j] == Q(ys[j] * 2**j, 3**S[j]) for j in range(len(ys)))
        for j in range(1, 9):
            if not bits[j]:
                continue
            s, t, v = 3, 3 + 3 * j, 30
            # configuration: S_t - interp(S) == 1 exactly, and 2-exponents cancel
            if 27 * S[t] - ((27 - 3 * j) * S[s] + 3 * j * S[v]) != 27 or 9 * t - (9 - j) * s - j * v != 0:
                cfg_bad += 1
            gap = ys[t]**9 - 3**9 * ys[s]**(9 - j) * ys[v]**j
            pos += gap > 0; neg += gap < 0; zero += gap == 0
            wgap = W[t]**9 - W[s]**(9 - j) * W[v]**j        # same comparison, multipliers removed
            if (wgap > 0) != (gap > 0):
                wsign_bad += 1
            # excess in log_3: log3 y_t - interp(log3 y) - 1 = E_t - interp(E); scale by x
            e = ln3(ys[t]) - (Decimal(9 - j) * ln3(ys[s]) + Decimal(j) * ln3(ys[v])) / 9 - 1
            ex = e * Decimal(x)
            ex_min = ex if ex_min is None or ex < ex_min else ex_min
            ex_max = ex if ex_max is None or ex > ex_max else ex_max
    res[sign] = (pos, neg, zero, cfg_bad, wsign_bad, len(seeds), ex_min, ex_max)
    print(f"sign {sign:+d}: pos={pos} neg={neg} zero={zero} config_violations={cfg_bad} "
          f"W-chord_disagreements={wsign_bad} distinct_seeds={len(seeds)}")
    print(f"   x*(log3 excess) range: [{float(ex_min):.4f}, {float(ex_max):.4f}]  "
          f"(W179 band allowance 27/x corresponds to x*log3(1+9/x) ~ {9/1.0986:.3f})")

# author-lift agreement (re-implements the W179 lift independently of the author file)
def lift(w, sign):
    x = y = 1 << len(w); u = 1
    for j, b in enumerate(w):
        if y % 2 != b:
            x += 1 << j; y += u
        y = (3**b * y + sign * b) // 2; u *= 3**b
    return x
agree = all(lift(word((0,) + m + (0,)), s) == seed(word((0,) + m + (0,)), s)
            for s in (1, -1) for m in product(range(2), repeat=8))
print("seed agreement with lifting method, both signs:", agree)
