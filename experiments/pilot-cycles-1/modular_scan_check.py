#!/usr/bin/env python3
"""Independent modular cross-check of the determinant scan in cycles.py.

Solves b*p - a*q = D by residues modulo b, without importing cycles.py.
"""

from fractions import Fraction

a, b = 103768467013, 65470613321
Q, N, P = 137500000000, 137528045311, 217976794617

# The Farey determinant identity used by the main script.
assert (114208327604 * b - a * 72057431991) == 1
assert (b + 72057431991) == 137528045312

inv_a = pow(a, -1, b)
assert (a * inv_a) % b == 1

feasible = []
for D in range(1, 100000):
    q0 = (-D * inv_a) % b
    n = (Q - q0 + b - 1) // b
    q = q0 + n * b
    if q > N:
        continue
    assert (D + a * q) % b == 0
    p = (D + a * q) // b
    assert b * p - a * q == D
    if p < P:
        feasible.append((D, p, q))
        break

assert feasible, "no feasible determinant found"
D0, p0, q0 = feasible[0]
print("first feasible (D,p,q) =", (D0, p0, q0))
print("D0 =", D0)
print("p0 =", p0, " difference P-p0 =", P - p0)
print("q0 =", q0, " q0-Q =", q0 - Q, " N-q0 =", N - q0)
print("candidate above L =", Fraction(p0, q0) - Fraction(a, b))
print("candidate above U =", Fraction(p0, q0) - Fraction(114208327604, 72057431991))

count_any_q = 0
for D in range(1, D0):
    q0 = (-D * inv_a) % b
    n = (Q - q0 + b - 1) // b
    q = q0 + n * b
    if q <= N:
        count_any_q += 1
print("D < D0 with any q in [Q,N], regardless of p:", count_any_q)
print("N-Q =", N - Q, " b =", b, " N-Q < b:", N - Q < b)
