"""Finite algebra behind AlternatingTags. The limit assertions are not simulated."""

from collections import Counter
from fractions import Fraction
from math import comb


def step(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def advance(x, n):
    for _ in range(n):
        x = step(x)
    return x


def states(a, n):
    x, y = a, 3*a+2
    t, u = 0, 1
    lead = True
    for _ in range(n):
        t += x % 2
        u += y % 2
        x, y = step(x), step(y)
        lead = lead and u > t
    return (x, y), (t, u), lead


def lifts():
    size = 0
    for l in range(8, 13):
        for d in range(8, min(l, 10)+1):
            stride = 2**l * 3**d
            inv = pow(3**d, -1, 2**l)
            for z in range(2**l):
                _, tags, lead = states(z, l)
                for v in range(5651, 3**d, 6561):
                    a = 2**70 + (v-2**70) % 3**d
                    a += 3**d * ((z-a)*inv % 2**l)
                    assert a % 2**l == z and a % 3**d == v
                    assert 2**70 <= a < a+stride < 2**70+2**35
                    x, s, ok = states(a, l)
                    y, t, shifted = states(a+stride, l)
                    assert tags == s == t and lead == ok == shifted
                    for i, k in enumerate(tags):
                        assert y[i]-x[i] == 3**(d+k)
                        error = 2**l*x[i]-3**k*a
                        assert 0 <= error <= 2**(3*l+4)
                    size += 1
    return size


def rotations():
    K, l = 64, 10
    n = 0
    for j in range(-4, 5):
        for m in range(1, 10):
            left = 2**K + m*2**59
            right = left+2**32
            scale = Fraction(3)**j
            D = 0
            while scale*left >= 2**(K+1):
                scale /= 2
                D += 1
            while scale*left < 2**K:
                scale *= 2
                D -= 1
            assert 2**K <= left*scale < right*scale <= 2**(K+1)
            # Expand the two interval operations independently of the closed form.
            tree = Counter({(left*scale, right*scale, 5*K-D): 1})
            for _ in range(l-D):
                future = Counter()
                for (a, b, t), count in tree.items():
                    for f in (1, 3):
                        future[f*a/2, f*b/2, t-1] += count
                tree = future
            expected = Counter()
            for i in range(l-D+1):
                f = Fraction(3)**(j+i)/2**l
                expected[left*f, right*f, 5*K-l] = comb(l-D, i)
            assert tree == expected
            n += 1
    return n


def check_triples():
    seen = Counter()
    for K in range(14, 25):
        for a in range(2**K+(5651-2**K) % 6561, 2**(K+1), 6561):
            x = 65536*((a-5651)//6561)+56444
            triple = (x, 9*x+8, 81*x+80)
            assert tuple(advance(w, 16) for w in triple) == (3*a+2, a, 3*a+2)
            word = tuple(int(advance(w, 5*K+16) > 2) for w in triple)
            b, c = (int(advance(w, 5*K) > 2) for w in (a, 3*a+2))
            assert word == (c, b, c)
            seen[states(a, K)[2], c-b] += 1
    assert all(seen[True, sign] for sign in (-1, 1))
    return sum(seen.values())


if __name__ == "__main__":
    print(f"Verified {lifts()} residue lifts, {rotations()} rotated intervals "
          f"and {check_triples()} triples including both strict directions.")
