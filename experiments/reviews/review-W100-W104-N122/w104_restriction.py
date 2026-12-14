"""W104's substring bound: numbers and the congruences it uses, checked on real block seeds."""
from math import log2
from fractions import Fraction as F
def T(x): return (3*x+1)//2 if x & 1 else x//2
for M in (8, 9, 10, 12, 20):
    print("M", M, "liminf P(k)/k >=", 13/((M+2)*log2(3) - (M+5)))
assert all(F(3**(p+1), 2**(p+4)) > 2 for p in range(9, 200))
for seed in (886236482089156874751, 20026414258413234297508351):
    x = seed; states = [x]; R_used = []
    while True:
        p = 0; y = x
        while y & 1: y = T(y); p += 1
        if p < 9: break
        ok = True
        for b in (0, 1, 0, 0):
            if y & 1 != b: ok = False; break
            y = T(y)
        if not ok: break
        assert y == (3**(p+1)*(x+1) - 2**p) // 2**(p+4) and (3**(p+1)*(x+1) - 2**p) % 2**(p+4) == 0
        assert y + 2 <= F(3**(p+1), 2**(p+4)) * (x + 2) and y > x
        assert (16*y + 1) % 3**(p+1) == 0
        states.append(y); x = y
    print("seed", seed, "blocks", len(states) - 1, "all block identities hold")
