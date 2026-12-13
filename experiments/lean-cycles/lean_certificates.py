"""Check, with exact rationals, that the constants and inequalities stated in Collatz/Cycles.lean hold.

Run: python3 lean_certificates.py   (needs constants.py beside it; standard library only).

The Lean file states 32-digit enclosures of ln 2 and ln 3 (lemmas C1, C2) and derives every
certificate (E-lemmas) from them by linear arithmetic.  This script re-derives each E-lemma from
the same four rationals, so if it passes, linarith has a certificate.
"""
from fractions import Fraction as F
from constants import L2, U2, L3, U3

D = 10**32
l2, u2 = F(69314718055994530941723212145817, D), F(69314718055994530941723212145818, D)
l3, u3 = F(109861228866810969139524523692252, D), F(109861228866810969139524523692253, D)
assert l2 < L2 and U2 < u2 and l3 < L3 and U3 < u3, 'enclosures must contain the true values'

UNIT = 2**60


def lo(c2, c3):
    """least value of c2 ln2 + c3 ln3 over the box"""
    return c2*(l2 if c2 >= 0 else u2) + c3*(l3 if c3 >= 0 else u3)


def check(name, a, b, p, q, X0):
    # E1  a ln2 < b ln3
    assert lo(-a, b) > 0, name + ' left'
    # E2  q ln3 < p ln2  (not needed by the dichotomy, kept as a sanity check)
    assert lo(p, -q) > 0, name + ' right'
    # E3  q (b+q) < 3 X0 ((p (b+q) + 1) ln2 - q (b+q) ln3)
    assert 3*X0*lo(p*(b+q) + 1, -q*(b+q)) > q*(b+q), name + ' gap'
    # E4  (a + p - 1) ln2 < (b + q) ln3
    assert lo(-(a+p-1), b+q) > 0, name + ' far'
    # determinant and the far bound
    assert p*b == a*q + 1
    print('%s ok: K < %d forces L/K = %d/%d, else L >= %d' % (name, b+q, p, q, a+p))


check('A, X0 = 2^71', 103768467013, 65470613321, 114208327604, 72057431991, 2**71)
check('C, X0 = 28955*2^60', 1193652440098, 753110839881, 217976794617, 137528045312, 28955*UNIT)
check('D, X0 = 44247*2^60', 1193652440098, 753110839881, 217976794617, 137528045312, 44247*UNIT)
# E8  exclusion of the exact ratio P/Q at 44247*2^60:  Q <= 3 X0 (P ln2 - Q ln3)
assert 3*44247*UNIT*lo(217976794617, -137528045312) >= 137528045312
# and it is NOT excluded at 44246*2^60 (so 44247 is the least multiple of 2^60 that works)
assert 3*44246*UNIT*(217976794617*u2 - 137528045312*l3) < 137528045312
print('E8 ok: P/Q excluded for X0 = 44247*2^60, not for 44246*2^60')
# E9  exclusion of 114208327604/72057431991 at 3781*2^60, not at 3780*2^60
assert 3*3781*UNIT*lo(114208327604, -72057431991) >= 72057431991
assert 3*3780*UNIT*(114208327604*u2 - 72057431991*l3) < 72057431991
print('E9 ok: 114208327604/72057431991 excluded for X0 = 3781*2^60, not for 3780*2^60')
# Hercher and N13 arithmetic used by the glue theorems
q0, Q, b2 = 72057431991, 137528045312, 753110839881
assert q0 < 137500000000 < Q < 2*q0
assert 6*Q < b2 + Q < 7*Q
print('glue arithmetic ok')
