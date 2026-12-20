"""Audit N2442, section 1: exact proportion of residues mod 2^n failing (3)
versus the claimed 2 n e^{-2u}.  Parities of a uniform residue mod 2^n are n fair coins
(bijection checked in s1), so the proportion is an exact random-walk probability:
  fail  <=>  exists 1<=l<=n with |S_l - l/2| > sqrt(uR),  S_l ~ Bin(l,1/2),  n = floor(R)."""
import math
from fractions import Fraction

def fail_prob(n, R, u):
    # W_l = 2 S_l - l  (simple +-1 walk); fail iff |W_l| > 2 sqrt(uR) for some l<=n
    w2 = 4*u*R                    # fail iff W_l^2 > w2
    w = math.isqrt(int(math.floor(w2 + 1e-12)))
    while (w+1)**2 <= w2 + 1e-12: w += 1
    while w*w > w2 + 1e-12: w -= 1
    # count paths with |W_l| <= w for all l
    cur = {0: 1}
    for l in range(n):
        nxt = {}
        for pos, c in cur.items():
            for s in (-1, 1):
                p = pos + s
                if abs(p) <= w:
                    nxt[p] = nxt.get(p, 0) + c
        cur = nxt
        if not cur: break
    stay = sum(cur.values())
    return 1 - Fraction(stay, 2**n)

worst = (0, None)
worst_nontrivial = (0, None)
cases = 0
for n in list(range(1, 61)) + [80, 100, 150, 200, 300, 400, 600]:
    for frac in (0.0, 0.3, 0.7, 0.999):
        R = n + frac
        for u in (0.05, 0.1, 0.25, 0.5, 0.75, 1, 1.25, 1.5, 2, 2.5, 3, 4, 5, 6, 8):
            p = float(fail_prob(n, R, u))
            bound = 2*n*math.exp(-2*u)
            cases += 1
            assert p <= bound + 1e-15, (n, R, u, p, bound)
            r = p/bound
            if r > worst[0]: worst = (r, (n, R, u, p, bound))
            if bound < 1 and r > worst_nontrivial[0]: worst_nontrivial = (r, (n, R, u, p, bound))
print("cases checked:", cases)
print("max of exact_fail/(2 n e^{-2u}) overall: %.4f at (n,R,u,exact,bound)=%s" % worst)
print("max restricted to bound<1:               %.4f at (n,R,u,exact,bound)=%s" % worst_nontrivial)

# brute force cross-check of the DP against real Collatz residues (n<=14), a few (R,u)
def T(x): return (3*x+1)//2 if x & 1 else x//2
for n, frac, u in ((10, 0.5, 1.0), (12, 0.2, 0.5), (14, 0.9, 1.5), (14, 0.0, 2.0)):
    R = n + frac
    fails = 0
    for z in range(2**n):
        v, q, bad = z, 0, False
        for l in range(1, n+1):
            q += v & 1; v = T(v)
            if (2*q - l)**2 > 4*u*R: bad = True; break
        fails += bad
    assert Fraction(fails, 2**n) == fail_prob(n, R, u)
    print("n=%d R=%.2f u=%.2f: failing residues by brute force over all z mod 2^n = %d = DP value; "
          "proportion %.5f <= 2n e^-2u = %.5f" % (n, R, u, fails, fails/2**n, 2*n*math.exp(-2*u)))
