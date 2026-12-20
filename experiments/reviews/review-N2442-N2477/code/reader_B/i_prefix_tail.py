"""Audit of the tail bound behind the exceptional proportion quoted by N2477 from N2442:
for fair coins, P(some prefix 1<=l<=n has |#heads - l/2| > sqrt(u R)) <= 2 n e^{-2u} <= 2 n 2^{-2u} whenever n <= R.
Exact rational dynamic programming (no floats in the probabilities)."""
from fractions import Fraction
import math
worst = 0.0
for n in range(1, 81):
    for frac in (0.0, 0.5, 0.999):
        R = n + frac
        for u in (0.5, 1.0, 2.0, 3.0, 5.0):
            thr = math.sqrt(u * R)
            # states: number of heads k after l tosses, alive if |k - l/2| <= thr for every prefix
            alive = {0: 1}
            for l in range(1, n + 1):
                nxt = {}
                for k, c in alive.items():
                    for kk in (k, k + 1):
                        if abs(kk - l / 2) <= thr:
                            nxt[kk] = nxt.get(kk, 0) + c
                alive = nxt
            pfail = 1 - Fraction(sum(alive.values()), 2 ** n)
            bound = 2 * n * math.exp(-2 * u)
            assert float(pfail) <= bound + 1e-15, (n, R, u)
            if pfail > 0: worst = max(worst, float(pfail) / bound)
print("prefix tail bound holds for all n<=80, R in {n, n+.5, n+.999}, u in {.5,1,2,3,5}; largest exact/bound ratio = %.4f" % worst)
