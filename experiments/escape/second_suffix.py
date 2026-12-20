"""Exact certificate and small examples for Second-suffix.md, Python 3.9+."""

from fractions import Fraction as F
from itertools import combinations
from math import comb


def certificate():
    # log2(a/b) <= c iff a^v <= 2^u b^v for c=u/v.
    def upper(x, c):
        return x.numerator**c.denominator < x.denominator**c.denominator << c.numerator

    p, P, eta = F(".63092"), F(".630931"), F("1e-7")
    assert upper(F(3), 1 / p) and not upper(F(3), 1 / (P - 2 * eta))
    assert 3 * p**2 > 1 and 1 - p / (1 + 2 * eta) < F(".37")
    h0, h = F(".13568"), F(".13569")
    rows = [
        (".76", "2.0589", "1.6629"),
        (".915", "3.5564", "3.4282"),
        (".8568", "2.804", "2.5809"),
        (".7898", "2.2502", "1.9097"),
    ]
    for row in rows:
        q, a, b = map(F, row)
        assert upper(1 / (1 - q), a)
        assert not upper(q / (1 - q), b)
    for i, z in enumerate([F(".17"), F(".31")]):
        _, a, b = map(F, rows[i])
        assert a * z - b * (p / (1 - z) - P) < h
        assert (-1) ** i * (a - b * p / (1 - z) ** 2) > 0

    _, A, B = map(F, rows[2])
    _, C, D = map(F, rows[3])
    M = C + D * p
    a = B * M
    b = h0 * (A + M) - A * C - B * (M * P + C * p)
    c = C * p * (A + B * P - h0)
    assert a > 0 and b**2 - 4 * a * c < F("-.00029")
    assert h0 + D / 200000 < h
    print("PASS entropy tangents and quadratic, discriminant", b**2 - 4 * a * c)


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def cut(i, n):
    s = 0
    while n * 3 ** (s + 1) <= 2**i:
        s += 1
    assert n * 3**s <= 2**i < n * 3 ** (s + 1)
    return s


def emit(d, r):
    mod = 3**r
    inverse = pow(2**d, -1, mod)
    for ones in combinations(range(1, d), r - 1):
        f = 1
        for i in ones:
            f = 3 * f + 2**i
        v = f * inverse % mod or mod
        assert 2**d * v % mod == f % mod
        yield v


def listing(n):
    # Find floor(2^(.13569*n)) by integer bisection.
    a, b = 1, 1 << (1 + 13569 * n // 100000)
    power = 1 << (13569 * n)
    while b > a + 1:
        mid = (a + b) // 2
        if mid**100000 <= power:
            a = mid
        else:
            b = mid
    direct, forwarded = {1}, set()
    for j in range(1, 37 * n // 100 + 1):
        for r in range(1, j + 1):
            if comb(j, r) <= a:
                direct.update(emit(j, r))
        if not 17 * n < 100 * j < 31 * n:
            continue
        m = n - j
        r = cut(n, n) - cut(m, n)
        if r < 1:
            continue
        for d in range(r, m + 1):
            if comb(d, r) > a:
                continue
            for v in emit(d, r):
                if 3 * n * v <= 2**j:
                    continue
                y = v
                k = f = 0
                for i in range(j):
                    if y % 2:
                        f = 3 * f + 2**i
                        k += 1
                    y = step(y)
                assert 2**j * y == 3**k * v + f
                forwarded.add(y)
    return {y for y in direct | forwarded if y <= 3**n}, len(forwarded - direct)


def tests():
    examples = new = valid = 0
    for n in [24, 32, 40, 48, 56, 64]:
        targets, extra = listing(n)
        new += extra
        examples += len(targets)
        # Independently construct eligible word endpoints and check coverage.
        for j in range(1, 37 * n // 100 + 1):
            for x in range(1, 2000, 2):
                y, k = x, 0
                for _ in range(j):
                    k += y % 2
                    y = step(y)
                if y > 3**k or comb(j, k) ** 100 > 1 << (13 * n):
                    continue
                assert y in targets
                valid += 1
    assert new and valid
    print(
        "PASS target counts, new via second suffix, checked direct paths",
        examples,
        new,
        valid,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    certificate()
    tests()
