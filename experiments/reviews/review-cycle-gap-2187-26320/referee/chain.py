"""Referee's own check of the final inequality chain, with 90-digit Decimal logs (not the author's series).

Reads the per-cell deficits (author's A.txt/B.txt and, if present, the referee's ref_A.txt/ref_B.txt),
re-checks the ratio brackets at C, computes the coefficient bound, margins, the zero-deficit ceiling,
the grid-only bound and the loss needed to reach 2075.
"""
import sys
from pathlib import Path
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
getcontext().prec = 90
EPS = Decimal(10) ** -85
def enc(x):
    v = Decimal(x).ln(); return Fr(v - EPS), Fr(v + EPS)
l2, u2 = enc(2); l3, u3 = enc(3)
V = 2**60; n = 49; S = 4096
ROWS = {'A': (103768467013, 65470613321, 114208327604, 72057431991, 2187, 15000),
        'B': (1193652440098, 753110839881, 217976794617, 137528045312, 26320, 13100)}
here = Path(__file__).resolve().parent
author = here.parent / 'author/friends/cycle-gap'
def deficits(path, col):
    if not path.exists(): return None
    rows = [list(map(int, s.split())) for s in path.read_text().split('\n') if s.strip()]
    if len(rows) != n + 1: return None
    return rows
def f(x, k=6): return f"{float(x):.{k}f}"
for row, (a, b, p, q, C, rate) in ROWS.items():
    T = rate * (n + 1) * S // 100000
    D = C * V
    # brackets
    assert p * b - a * q == 1
    assert a * u2 < b * l3 and p * l2 > q * u3            # a/b < log2 3 < p/q
    assert (p + a - 1) * u2 < (q + b) * l3                 # K < b+q when L < a+p
    lhs = (Fr(p, q) + Fr(1, q * (q + b))) * l2 - u3
    rhs = Fr(1, 3 * D)
    assert lhs > rhs
    t_forced_one = 2 * p > a + p
    dlo, dhi = p * l2 - q * u3, p * u2 - q * l3
    eta = dhi + Fr(q, 3 * 2075 * V - 1)
    assert 4 * q * eta < 12
    R = Fr(q) / (3 * V * dlo)
    grid = 1 / (2 * l2) + Fr(1, q)
    def bound(Fdef):
        loss = Fr((q - 2 * n) * T - Fdef, q * (n + 1) * S)
        return R * (grid - loss) / (1 - 2 * eta), loss
    print(f"Row {row}: C={C}, T={T}, period a+p={a+p}, bracket ratio lhs/rhs={f(lhs/rhs,4)}, 4q*eta={f(4*q*eta,3)}, R={f(R,4)}, t forced to 1: {t_forced_one}")
    print(f"  grid only (U=0): {f(R*grid/(1-2*eta))}")
    print(f"  zero deficit, open-group ends: {f(bound(0)[0])};  ceiling with no ends and F=0: {f(R*(grid-Fr(T,(n+1)*S))/(1-2*eta))}")
    need = grid - Fr(2075) * (1 - 2 * eta) / R
    print(f"  loss needed for 2075: {f(need,5)} (cap of this T: {f(Fr(T,(n+1)*S),5)})")
    for label, path in (('author', author / f'{row}.txt'), ('referee', here / f'ref_{row}.txt')):
        rows = deficits(path, 3)
        if rows is None:
            print(f"  {label}: deficits not available"); continue
        Fdef = sum(r[3] if label == 'author' else (r[4] << 64) + r[5] for r in rows)
        bd, loss = bound(Fdef)
        slack = (C - bd) * (1 - 2 * eta) / R * q * (n + 1) * S   # extra deficit that still keeps bound < C
        print(f"  {label}: F={Fdef}, loss={f(loss,12)}, coefficient bound={f(bd,9)} -> {'PROVES' if bd < C else 'FAILS'} C={C}; F may grow by {f(slack/Fdef*100,3)}% before failing")
        # smallest integer level this exact F would also certify (F was computed at D=C*V, so only C itself is certified)
