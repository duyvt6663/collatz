#!/usr/bin/env python3
"""Independent recount of the N13 window deficit (reviewer C).

Written from the statement on map item N13 only; the author's cycles.py /
reverse_count.py were not available to this reviewer. Exact integer / Fraction
arithmetic for the DP; logs via decimal at 80 digits.
"""
from decimal import Decimal, getcontext
from fractions import Fraction
from collections import defaultdict
import sys

getcontext().prec = 80
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
LOG23 = LN3 / LN2

a, b = 1193652440098, 753110839881
P, Q = 217976794617, 137528045312
NWIN = 44
CAP = 70
SCALE = 16
MUP_COEF = 44247          # M < 44247 * 2^60 (section 1)
TARGET = 28955            # threshold coefficient of 2^60


def section1():
    out = {}
    out['Pb-aQ'] = P * b - a * Q
    out['a/b<log2 3<P/Q'] = Decimal(a) / b < LOG23 < Decimal(P) / Q
    delta = P * LN2 - Q * LN3
    out['delta'] = delta
    out['Q/(3 delta)/2^60'] = Decimal(Q) / (3 * delta) / Decimal(2) ** 60
    # rounding claim: K >= b+Q  =>  L >= a+P
    out['(b+Q)log2 3 - (a+P-1)'] = (b + Q) * LOG23 - (a + P - 1)
    # ratio strictly above P/Q, K <= b+Q-1, M >= TARGET*2^60:
    M = Decimal(TARGET) * Decimal(2) ** 60
    K = b + Q - 1
    # crude version as written: need 1/(QK) >= 1/(3 M ln2)
    out['crude: 3 M ln2 /(Q K) (need >=1)'] = 3 * M * LN2 / (Q * K)
    out['crude fails above K ='] = int(3 * M * LN2 / Q)
    # full version: D >= ln2/Q + K delta/Q must be >= K/(3M)
    out['full: (ln2/Q + K delta/Q) / (K/(3M)) (need >=1)'] = (LN2 / Q + K * delta / Q) / (K / (3 * M))
    out['t_max'] = (b + Q - 1) // Q
    out['4 D Q (t=6), need <10'] = 4 * 6 * delta * Q
    out['max ln2*2^r on [0,1]'] = 2 * LN2
    return out, delta


def intervals():
    cuts = sorted(set([(-j * P) % Q for j in range(NWIN + 1)] + [Q]))
    assert cuts[0] == 0
    return list(zip(cuts[:-1], cuts[1:]))


def cost(H, R):
    # floor(16 (1-2^-H) / (1 + R/Q)) = floor(16 (2^H-1) Q / (2^H (Q+R)))
    if H == 0:
        return 0
    num = SCALE * ((1 << H) - 1) * Q
    den = (1 << H) * (Q + R)
    return num // den


def window_dp(z, w):
    f = [(z + j * P) // Q for j in range(NWIN + 1)]
    for j in range(NWIN + 1):  # floor constant on [z,w)
        assert (w - 1 + j * P) // Q == f[j]
    R = [z + j * P - Q * f[j] + (w - z) for j in range(NWIN + 1)]
    assert all(r <= Q for r in R)
    states = {(0, 0): 1}
    for j in range(1, NWIN + 1):
        df = f[j] - f[j - 1]
        ns = defaultdict(int)
        for (h, c), m in states.items():
            for H in range(0, h + df):      # a = h + df - H >= 1
                cc = c + cost(H, R[j])
                if cc < CAP:
                    ns[(H, cc)] += m
        states = ns
    return f, states


def deficit():
    total = 0
    npaths = 0
    ones = 0
    per = []
    for z, w in intervals():
        f, states = window_dp(z, w)
        sub = 0
        for (H, c), m in states.items():
            s = f[NWIN] - H
            # W / 2^(s+1) with W = 44247*2^60*(1.4(w-z)+10)/Q
            Wnum = MUP_COEF * (1 << 60) * (14 * (w - z) + 100)
            Wden = 10 * Q * (1 << (s + 1))
            per_path = 1 + Wnum // Wden
            sub += m * (CAP - c) * per_path
            ones += m * (CAP - c)
            npaths += m
        per.append((z, w, sub))
        total += sub
    return total, npaths, ones, per


if __name__ == '__main__':
    s1, delta = section1()
    for k, v in s1.items():
        print(f'{k}: {v}')
    tot, npaths, ones, per = deficit()
    print('intervals:', len(per))
    print('retained paths:', npaths)
    print('sum (70-c) over paths (the "1+" part):', ones)
    print('DEFICIT:', tot, ' claimed 565835263630  match:', tot == 565835263630)
    # U bound and final
    Ufr = Fraction(CAP * Q - tot, (4 * CAP + SCALE * NWIN) * Q)
    U = Decimal(Ufr.numerator) / Decimal(Ufr.denominator)
    print('U lower bound (K=Q):', U)
    mean_bd = (1 / (1 - 12 * delta)) * (1 / (2 * LN2) + Decimal(1) / Q - U)
    Mb = Decimal(Q) / (3 * delta) * mean_bd / Decimal(2) ** 60
    print('final M bound / 2^60:', Mb, ' < 28955:', Mb < TARGET)
    # slack: smallest U that still gives < 28955
    needU = 1 / (2 * LN2) + Decimal(1) / Q - Decimal(TARGET) * Decimal(2) ** 60 * 3 * delta / Q * (1 - 12 * delta)
    print('U needed for 28955:', needU)
    maxdef = CAP * Q - needU * (4 * CAP + SCALE * NWIN) * Q
    print('largest deficit that still closes:', maxdef, ' margin factor:', maxdef / tot)
