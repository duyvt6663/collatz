"""Arithmetic checks for the finite count of exceptional scales."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random


def constants():
    assert 3**200 < 2**317
    assert Q(8, 5) - Q(317, 200)*Q(257, 256) > Q(117, 20000)
    assert (Q(3, 2)**20 >= 3 and Q(9, 8)**20 >= 9)
    assert 3**20 <= 2**256 and Q(1, 1500) > Q(1, 1536)
    assert Q(1, 1536) - Q(2, 4096) == Q(1, 6144) > Q(1, 8192)
    # log(49152d) <= 16d since 49152d <= 2^(16d), d >= 1.
    assert 10**6*2**26*16 <= 2**50
    for d in range(2, 129):
        m = 4096*d
        assert comb(m+d, d) < 2**(14*d)
        assert int(m*(1 + Q(1, 1536))) + 1 < 2**13*d
        pattern_cap = 2**(26+28*d)*d**2
        ncap = 2**(50+2*d)*d**13
        assert pattern_cap*ncap*64*d == 2**(82+30*d)*d**16


def floor_q(x):
    return x.numerator//x.denominator


def mesh():
    rng = Random(4364)
    for d in range(2, 64):
        m = 4096*d
        need = 1 + Q(1, 1536)
        for _ in range(10):
            p = Q(rng.randint(0, 30000), 10000)
            q = max(need-p, Q(rng.randint(0, 30000), 10000))
            total = floor_q(m*min(p, need)) + floor_q(m*min(q, need))
            for _ in range(1, d):
                a = rng.randint(0, 10000)
                b = rng.randint(0, 10000-a)
                i, j = floor_q(Q(m*a, 10000)), floor_q(Q(m*b, 10000))
                k = max(0, m-i-j-2)
                assert 10000*k <= m*(10000-a-b)
                total += i+j+k
            assert Q(total, m) >= d + Q(1, 6144)


def crossings():
    count = 0
    # Test the inverse and return formulas at small scales.
    # Neither the 2^256 hypothesis nor the asymptotic estimate is used here.
    for x in range(11, 40001):
        K = x-1
        y, W, M = x, 1, 1
        terms, returns = [], 0
        prev = None
        while y**5 <= K**8:
            returns += y % 18 == 9
            if y % 2:
                if prev != 'A':
                    terms.append(Q(W, M))
                y, W, M = (3*y-1)//2, W*2, M*3
                prev = 'A'
            elif y % 8 == 0:
                if prev == 'A':
                    terms.append(-Q(W, M))
                y, W, M = 9*y//8, W*8, M*9
                prev = 'B'
            else:
                break
        else:
            if prev == 'A':
                terms.append(-Q(W, M))
            assert len(terms) <= 2*returns+2
            assert x - sum(terms) == Q(W*y, M)
            assert all(abs(u.numerator) < abs(v.numerator)
                       and u.denominator < v.denominator
                       for u, v in zip(terms, terms[1:]))
            assert sum(map(abs, terms)) < x
            for size in range(1, len(terms)+1):
                assert all(sum(s) for s in combinations(terms, size))
            # Padding by opposite terms preserves the congruence but puts
            # the padded row on a zero-subsum exceptional subspace.
            bad = terms + [Q(2, 3), -Q(2, 3)]
            assert sum(bad) == sum(terms) and sum(bad[-2:]) == 0
            count += 1
    assert count > 0
    return count


if __name__ == "__main__":
    constants()
    mesh()
    print("127 dimension bounds, 620 mesh tests, finite crossings:", crossings())
