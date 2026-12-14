"""Referee's own table builder for the cycle-gap residue count (written from DRAFT.md, not from the author's code).

Usage: python3 ref_tables.py ROW [lo_hi_mode]
  ROW = A or B.  lo_hi_mode = own (default; rigorous bounds from 90-digit Decimal logs)
Prints a text table for ref_count on stdout.
"""
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import factorial

getcontext().prec = 90
V = 2**60
ROWS = {'A': dict(a=103768467013, b=65470613321, p=114208327604, q=72057431991, C=2187, rate=15000),
        'B': dict(a=1193652440098, b=753110839881, p=217976794617, q=137528045312, C=26320, rate=13100)}
n, S, Bbits = 49, 4096, 40
EPS = Decimal(10) ** -85

def dec_bounds(x):
    """Rigorous rational enclosure of ln(x) from a 90-digit Decimal value."""
    v = Decimal(x).ln()
    return Fr(v - EPS), Fr(v + EPS)

LN2 = dec_bounds(2)
LN3 = dec_bounds(3)

def exp_lo(x):   # lower bound for e^x, x a Fraction >= 0
    v = (Decimal(x.numerator) / Decimal(x.denominator)).exp()
    return Fr(v) * (1 - Fr(1, 10**80))

def exp_hi(x):
    v = (Decimal(x.numerator) / Decimal(x.denominator)).exp()
    return Fr(v) * (1 + Fr(1, 10**80))

def price(vq, q, h):
    """W24 lower price: floor(S * max(1/2, sum_{k<=9} (-0.69315 v)^k/k!) * (1-2^-min(h,15)))."""
    x = Fr(69315, 100000) * Fr(vq, q)
    poly = sum((-x) ** k / factorial(k) for k in range(10))
    hh = min(h, 15)
    return (S * max(Fr(1, 2), poly) * (1 - Fr(1, 2 ** hh))).__floor__()

def build(row):
    R = ROWS[row]
    p, q, C = R['p'], R['q'], R['C']
    T = R['rate'] * (n + 1) * S // 100000
    bias = 175 * S // 1000
    slope = 170 * S // 1000
    top = (T - 1) // slope
    D = C * V
    delta_hi = p * LN2[1] - q * LN3[0]
    eta = delta_hi + Fr(q, 3 * 2075 * V - 1)
    assert 0 < eta and 4 * q * eta < 12
    cuts = sorted({(-j * p) % q for j in range(n + 1)}) + [q]
    inv = [pow(3, -(j + 1), 1 << 128) for j in range(n)]
    out = [f"{n} {T} {bias} {slope} {top} {S} {len(cuts) - 1}"]
    for cell, (z, w) in enumerate(zip(cuts, cuts[1:])):
        f = [(z + j * p) // q for j in range(n + 1)]
        fn = f[n]
        d = fn + 1 - Bbits
        # X = x0 / 2^(h0+d) lies in D/2^d * [(1-2 eta) 2^(z/q), 2^(w/q)]
        lo_real = Fr(D, 1) / Fr(2) ** d * (1 - 2 * eta) * exp_lo(Fr(z, q) * LN2[0])
        hi_real = Fr(D, 1) / Fr(2) ** d * exp_hi(Fr(w, q) * LN2[1])
        lo = lo_real.__floor__()
        hi = hi_real.__ceil__()
        assert 0 < lo < hi < 2 ** Bbits
        maxh = [top + f[j] - j for j in range(n + 1)]
        out.append(f"{z} {w} {lo} {hi}")
        out.append(' '.join(map(str, f)))
        for j in range(n + 1):
            vq = (z + j * p) % q + (w - z)
            assert vq <= q
            out.append(' '.join(str(price(vq, q, h)) for h in range(16)))
        for j in range(n):
            vals = []
            for h in range(maxh[j] + 1):
                e = f[j] - h - d
                v = (inv[j] << e) if e >= 0 else (inv[j] >> (-e))
                vals.append(v & ((1 << 64) - 1))
            out.append(' '.join(map(str, vals)))
    return '\n'.join(out) + '\n'

if __name__ == '__main__':
    sys.stdout.write(build(sys.argv[1]))
