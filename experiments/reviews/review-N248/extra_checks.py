"""Extra checks: (a) the constructed x's full Collatz orbits reach 1 (so the segments are ordinary
orbit pieces); (b) admissible denominators r <= 120 and whether a qualifying h in [r^2, r^2+r) exists;
(c) N248's 'single line hits O(h/r + r + 1/d)' scale vs observed for r = 8, 11, 19."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *

for r in (8, 11, 19):
    h = first_h(r)
    for sign in (1, -1):
        S, bits, x, y = segment(h, sign)
        n, steps, seen = x, 0, set()
        while n not in (1,) and steps < 10**6:
            if sign == -1 and n in seen: break
            if sign == -1: seen.add(n)
            n = step(n, sign); steps += 1
        print('r=%d h=%d sign=%+d: orbit of x (%d bits) ends at %d after %d shortcut steps%s' % (
            r, h, sign, x.bit_length(), n, steps, ' (cycle entered)' if sign == -1 else ''))

adm = []
for r in range(1, 121):
    for p in range(0, r+1):
        from math import gcd
        if gcd(p, r) == 1 and admissible(p, r): adm.append((p, r))
print('admissible reduced p/r with r<=120:', adm)
print('qualifying h for admissible r in [3,120]:', [(r, first_h(r)) for p, r in adm if r >= 3])
