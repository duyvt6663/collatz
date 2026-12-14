# Independent check of the explicit constant in W127 ("The effective constant").
# W99 shell bound: reciprocal sum over shell [2^(n-1),2^n) <= 2[(3^(3/5)/2)^n + (3/4)^n + (3/2^(8/5))^n].
import math
from fractions import Fraction

r = [3**0.6/2, 3/4, 3/2**1.6]
print("bases:", [round(x, 6) for x in r], "all < 0.99:", all(x < 0.99 for x in r))
loose = 2*3*sum(0.99**n for n in range(1, 20000))       # the doc's 594 (= 2*3*99)
exact = 2*sum(x/(1-x) for x in r)                         # the actual geometric sums
print("doc bound 2*3*sum 0.99^n =", round(loose, 6), "<= 594:", loose <= 594 + 1e-9)
print("actual sum of the three series =", round(exact, 4))
print("ln C <= 594/3 =", 198, "; 512 ln 2 =", round(512*math.log(2), 4), "; 198 < 512 ln 2:", 198 < 512*math.log(2))
print("sharper: ln C <= exact/3 =", round(exact/3, 4))

# The two ingredients of the shell count, checked by brute force for n <= 16:
# (i) additive part of 2^n T^n(x) - 3^A x is at most 3^n - 2^n, so outputs of x < 2^n with A <= 3n/5
#     are < 3^(3n/5) + (3/2)^n;  (ii) sum over all length-n parity words of 2^A is 3^n.
def T(x): return x//2 if x % 2 == 0 else (3*x+1)//2
ok = True
for n in range(1, 17):
    worst = 0; s2A = 0
    for x in range(2**n):            # each residue mod 2^n gives a distinct n-step parity word
        y = x; A = 0
        for _ in range(n):
            A += y & 1; y = T(y)
        add = 2**n*y - 3**A*x
        worst = max(worst, add)
        s2A += 2**A
        if A <= 3*n/5 and x > 0 and not (y < 3**(3*n/5) + 1.5**n): ok = False
    ok &= (worst == 3**n - 2**n) and (s2A == 3**n)
print("additive max = 3^n-2^n and sum 2^A = 3^n and low-A outputs below bound, n=1..16:", ok)
