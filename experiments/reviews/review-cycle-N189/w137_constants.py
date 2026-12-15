#!/usr/bin/env python3
"""Checks of the elementary constants in W137 (N189)."""
from fractions import Fraction as Fr
import math, random
c = math.log2(1.5)
print('log2(3/2) =', c, '< 3/5:', c < 0.6)
# step bounds for h = log2(x+1)
random.seed(2)
lo, hi = 9, -9
for _ in range(200000):
    x = random.randint(1, 10**random.randint(1, 30))
    y = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
    d = math.log2(y + 1) - math.log2(x + 1)
    lo, hi = min(lo, d), max(hi, d)
print(f'observed h_(i+1)-h_i in [{lo:.6f}, {hi:.6f}] (claimed [-1, {c:.6f}])')
# meeting point of h - j and h/2 - (3/5)(5h/4 - j)
h = Fr(1)
j = (h - h/2 + Fr(3,5)*Fr(5,4)*h) / (1 + Fr(3,5))
print('meeting point j/h =', j, ' height there /h =', h - j)
print('max weight of a short non-halving block =', Fr(5,4) / Fr(7,32), '=', float(Fr(5,4)/Fr(7,32)), '< 6')
print('log-ratio bound per block (3/5)*7 =', Fr(3,5)*7)
# piece-complexity bound: words of length m in a concatenation of r pieces each with <= C m words
for r in (1,2,5):
    for C in (1,2,3):
        for m in (1,5,50):
            assert r*C*m + (r-1)*(m-1) <= r*(C+1)*m
print('r*C*m + (r-1)(m-1) <= r(C+1)m: ok')
