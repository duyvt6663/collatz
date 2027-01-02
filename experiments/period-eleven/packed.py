"""Finite checks for the packing, clock and triple comparison.

Use Python 3.10+ with assertions on. This checks no asymptotic statement.
A zero bit in the triple test is local to the prescribed finite deadline.
"""

from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random


def step(n):
    return (3*n + 1)//2 if n % 2 else n//2


def tag(x, t):
    j = 0
    for _ in range(t):
        j += x % 2
        x = step(x)
    return x, j


def first(n, bound, limit):
    for t in range(limit + 1):
        if n % 2 and n <= bound:
            return t, n
        n = step(n)
    return None


def predicted(q):
    # First i with 4**i >= 4**q * 3**i.
    lo, hi = 0, 5*q
    assert q > 0 and 4**hi >= 4**q * 3**hi
    while hi - lo > 1:
        i = (hi + lo)//2
        if 4**i >= 4**q * 3**i:
            hi = i
        else:
            lo = i
    assert 4**lo < 4**q * 3**lo and 4**hi >= 4**q * 3**hi
    return hi


def triple(u, bound, length, d, lam):
    """Return records for a passing triple in section 6, or None."""
    assert u >= 2 and min(bound, length, d) > 0
    assert isinstance(lam, Fraction) and 0 < lam < 1
    q = u.bit_length()
    xs = (2*u, 2*u+1, 2*u+2)
    if tag(xs[0], d+1) != tag(xs[2], d+1):
        return None
    gap = 0
    x, y = xs[:2]
    for t in range(1, 3*q//4 + 1):
        gap += y % 2 - x % 2
        x, y = step(x), step(y)
        if 4*t >= q and not lam**2*q <= gap**2 <= q/lam**2:
            return None
    c = predicted(q)
    slack = length*(isqrt(q-1)+1)
    records = []
    for n in xs:
        rec = first(n, bound, c+slack)
        if rec is None or rec[0] < c-slack:
            return None
        records.append(rec)
    bits = tuple(int(first(z, 1, q) is not None) for _, z in records)
    if bits in ((0, 1, 0), (1, 0, 1)):
        return bits, tuple(records)
    return None


def probes():
    rng = Random(16124)
    samples = meetings = 0
    for r in (8, 12, 16, 20):
        h, s = r*r, r*r//4
        for _ in range(256):
            y = 2**h + rng.getrandbits(h)
            k = rng.randrange(3*r+1)
            n = 3**k*y
            x, j = tag(n, s)
            q = k+j
            d = q - rng.randrange(3)
            z = 3**d*y//2**s
            # The shift stays fixed across lifts, even with huge slopes.
            lift = 2**s * (1 + rng.getrandbits(12))
            x1, j1 = tag(3**k*(y+lift), s)
            z1 = 3**d*(y+lift)//2**s
            assert j == j1 and x1-x == 3**q*(lift//2**s)
            assert x1-3**(q-d)*z1 == x-3**(q-d)*z
            assert 0 <= 3**(d+1)*y//2**s-3*z <= 2
            a, i = tag(x, s)
            b, j2 = tag(z, s)
            if (a, q+i) == (b, d+j2):
                meetings += 1
                left = first(n, 31, 64*h)
                right = first(z, 31, 64*h-s)
                assert left and right
                assert left == (right[0]+s, right[1])
            samples += 1
    assert 0 < meetings < samples
    print("Aligned comparisons", samples, "meetings with matching first records", meetings)


def edges():
    count = 0
    for u in range(2, 1026):
        assert step(2*u) == u and step(2*u+1) == 3*u+2
        for a, b, c in product((0, 1), repeat=3):
            cost = Fraction(a != b, 2*u) + Fraction(b != c, 2*u+1)
            cap = Fraction(a != c, 2*u) + Fraction(a == c != b, u)
            assert cost <= cap
            count += 1
    print("Child edge bounds", count)
    # Assign arbitrary colors to x, 3x, 3x+1, 3x+2. The doubled edge
    # inherits the colors of x and 3x+2 by the actual shortcut.
    for a, *colors in product((0, 1), repeat=4):
        for e in range(3):
            if a != colors[e]:
                assert a != colors[2] or any(colors[i] != colors[i+1]
                                              for i in range(e, 2))


def prefixes():
    total = 0
    for d in range(1, 13):
        for v in range(2**d):
            u = 2**d+v
            tags = [tag(2*u+i, d+1) for i in range(3)]
            for i, (z, j) in enumerate(tags):
                assert tag(2*(u+2**d)+i, d+1) == (z+3**j, j)
            total += 1
    print("Three-path prefix lifts", total)


def examples():
    for v in range(4096):
        x = 3*v+2
        assert tag(16*v+8, 4) == tag(16*v+10, 4) == (x, 1)
        assert tag(16*v+9, 4) == (9*x-1, 3)
    print("Fixed residue triples", 4096)
    for u, pattern, times in [(300, (1, 0, 1), (14, 38, 14)),
                              (380, (0, 1, 0), (70, 24, 70))]:
        bits, records = triple(u, 31, 10, 3, Fraction(1, 4))
        assert bits == pattern
        assert all(first(2*u+i, 1, 1000) == (t, 1) for i, t in enumerate(times))
        print("u", u, "bits", bits, "records", records, "arrivals", times)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    probes()
    edges()
    prefixes()
    examples()
