#!/usr/bin/env python3
"""Check the bracket arithmetic of N13 section 4 (C08) at M >= 2^71."""
from decimal import Decimal, getcontext
getcontext().prec = 80
LN2, LN3 = Decimal(2).ln(), Decimal(3).ln()
L23 = LN3 / LN2
a, b = 103768467013, 65470613321
P, Q = 114208327604, 72057431991
M = Decimal(2) ** 71
print('Pb-aQ =', P * b - a * Q)
print('bracket:', Decimal(a) / b < L23 < Decimal(P) / Q)
print('b+Q =', b + Q, ' a+P =', a + P)
d = P * LN2 - Q * LN3
print('delta2 =', d, '  Q/(3 delta2)/2^71 =', Decimal(Q) / (3 * d) / M)
print('(b+Q) log2 3 - (a+P-1) =', (b + Q) * L23 - (a + P - 1))
K = b + Q - 1
print('ratio above P/Q excluded for K<=b+Q-1? (ln2/Q+K d/Q)/(K/(3M)) =', (LN2 / Q + K * d / Q) / (K / (3 * M)))
print('crude 3 M ln2/(Q K) =', 3 * M * LN2 / (Q * K))
print('second multiple 2Q < b+Q ?', 2 * Q < b + Q)
