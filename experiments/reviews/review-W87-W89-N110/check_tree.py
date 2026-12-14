"""Referee (W87-W89 review): the W85-W86 referee's independent model, re-targeted to W88 (H = 25250*2^60, theta = 0.57).
Original docstring: independent re-implementation of the W86 interval tree from the mathematics (exact rationals,
units c = x/B), compared with the author's fast.cpp truncated at depth H (unresolved = surviving classes).
For an odd start x = r mod 2^j the first j parities are those of r.  With p_i = 2^i/3^{k_i}:
  failing every prefix test  =>  c < (sum of p_i over odd i <= current) / (theta*m)   for each odd prefix
  nonconvergence             =>  c >= p_i*boost(u_i mod 3^min(k_i,8)) - S_i/(3B)        for each i <= j
A class survives depth j iff the lower bound is below the upper bound."""
import sys, subprocess
from fractions import Fraction as Fr
from functools import lru_cache
B = 25250 * 2**60   # the W88 test level H
theta = Fr(57, 100)

@lru_cache(None)
def boost(r, l):
    best = Fr(1)
    for t in range(1, 2*l + 1):
        if (r << t) % 3 == 1:
            w = (((r << t) - 1) // 3) % 3**(l - 1) if l > 1 else 0
            best = max(best, Fr(3, 2**t) * boost(w, l - 1))
    return best

def survives(r, j):
    u, k, S = r, 0, Fr(0)
    lo, hi = Fr(1), 1/theta
    tot, m = Fr(0), 0
    for i in range(j + 1):
        p = Fr(2**i, 3**k)
        l = min(k, 8)
        lo = max(lo, p * boost(u % 3**l, l) - S / (3*B))
        if lo >= hi: return False
        if i == j: break
        if u % 2:
            tot += p; m += 1; S += p
            hi = min(hi, tot / (theta * m))
            if lo >= hi: return False
            u = (3*u + 1) // 2; k += 1
        else:
            u //= 2
    return True

H = int(sys.argv[1])
alive, j0 = [1], 1                # depth 1: odd starts
if len(sys.argv) > 3:             # optional: restrict to one subtree r mod 2^j0 (a fast.cpp job)
    alive, j0 = [int(sys.argv[2])], int(sys.argv[3])
    assert survives(alive[0], j0)
for j in range(j0, H):
    alive = [r + (b << j) for r in alive for b in (0, 1)]
    alive = [r for r in alive if survives(r, j + 1)]
print("H", H, "independent survivors", len(alive))
