"""Audit N2442, section 1: identity (2), parity bijection, lifting statement.
Exact arithmetic only (Fractions / integers)."""
from fractions import Fraction

def T(x):
    return (3*x+1)//2 if x & 1 else x//2

# --- identity (2): H_i x_i - x = (1/3) sum_{j<i, x_j odd} H_j, exact rationals
BITS, IMAX = 12, 40
checked = 0
for x in range(1, 2**BITS):
    v, q, H = x, 0, Fraction(1)
    s = Fraction(0)              # sum of H_j over odd x_j, j<i
    for i in range(IMAX+1):
        assert H == Fraction(2**i, 3**q)
        assert H*v - x == s/3, (x, i)
        checked += 1
        if v & 1:
            s += H
            q += 1
            H = H*2/3
        else:
            H = H*2
        v = T(v)
print("identity (2): %d (x,i) pairs with 1<=x<2^%d, 0<=i<=%d: all exact equalities hold"
      % (checked, BITS, IMAX))

# --- also for a few hundred large random-looking starts and long times
import random
rng = random.Random(2442)
for _ in range(200):
    x = rng.getrandbits(300) | 1
    v, q, i, num = x, 0, 0, 0   # keep 3^(q) * 2^? scaled integers:  2^i x_i = 3^q x + off
    off = 0
    for i in range(1, 1500):
        if v & 1:
            off = 3*off + (1 << (i-1)); q += 1
        v = T(v)
        assert (v << i) == 3**q * x + off
print("affine form 2^i x_i = 3^q x + off: 200 random 300-bit starts, i<1500: ok")

# --- parity bijection residues mod 2^n <-> parity words of length n
for n in range(0, 15):
    words = set()
    for z in range(2**n):
        v, w = z, 0
        for l in range(n):
            w |= (v & 1) << l
            v = T(v)
        words.add(w)
    assert len(words) == 2**n
print("parity bijection: residues mod 2^n -> length-n parity words is a bijection for n=0..14")

# --- lifting: T^l(z+2^l) - T^l(z) = 3^{q_l(z)} exactly, first l parities equal, parity l flips
cnt = 0
exps_seen = set()
for z in range(1, 2**11):
    for l in range(0, 14):
        a, b2, q = z, z + 2**l, 0
        for j in range(l):
            assert (a & 1) == (b2 & 1)
            q += a & 1
            a, b2 = T(a), T(b2)
        assert b2 - a == 3**q
        assert (a & 1) != (b2 & 1)
        exps_seen.add(q % 2)
        cnt += 1
print("lifting by 2^l: %d cases, difference at date l is exactly 3^{q_l} (an odd NUMBER; "
      "exponent parities seen: %s)" % (cnt, sorted(exps_seen)))
