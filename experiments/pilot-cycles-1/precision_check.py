#!/usr/bin/env python3
"""Check that the continued-fraction prefix used for C08 is precision-stable."""

from decimal import Decimal, getcontext

EXPECTED_PREFIX = [
    1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1,
    9, 2, 5, 7,
]

for prec in (120, 250, 500, 1000):
    getcontext().prec = prec
    alpha = Decimal(3).ln() / Decimal(2).ln()
    terms = []
    y = alpha
    for _ in range(len(EXPECTED_PREFIX)):
        t = int(y)
        terms.append(t)
        y = 1 / (y - t)
    print(f"prec={prec}: first 26 CF terms = {terms}")
    print(f"prec={prec}: matches expected prefix = {terms == EXPECTED_PREFIX}")

# Reconstruct convergents from integer terms only, indexing a0 at 0.
p0, p1 = 0, 1
q0, q1 = 1, 0
for i, t in enumerate(EXPECTED_PREFIX):
    p0, p1 = p1, t * p1 + p0
    q0, q1 = q1, t * q1 + q0
    if i in (21, 22, 23):
        print(f"convergent[{i}] = {p1}/{q1}")
