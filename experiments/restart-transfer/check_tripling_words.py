"""Exact prefix and extrapolation checks for TriplingWords.md."""
from fractions import Fraction as F
from math import comb, prod


def odd_count(x, length):
    total = 0
    for _ in range(length):
        b = x % 2
        total += b
        x = (3**b*x+b)//2
    return total


def bernstein(values, m, shift):
    return F(sum(comb(m, i)*values[i+shift] for i in range(m+1)), 2**m)


def check():
    assert __debug__
    runs = 0
    for r in range(9, 240, 3):
        for a in range(1, 18):
            u = a*2**r - 5
            assert odd_count(u, r) == 2*r//3
            assert odd_count(3*u, r) == r-5
            runs += 1
    print(runs, "odd tripling prefixes verified")
    trials = 0
    for nodes in ([15, 21], [18, 21, 30, 39], [21, 24, 33, 36, 39, 48, 51, 57]):
        L = max(nodes)+1
        coefs = {r: prod(F(-u, r-u) for u in nodes if r != u) for r in nodes}
        for k in range(len(nodes)+1):
            values = {i: i**k for i in range(-4, L+1)}
            def at(r):
                return (bernstein(values, L-r, r-4)
                        - bernstein(values, L-r, 2*r//3))
            assert at(12) == 0
            assert at(0) == -12*sum(coefs[r]*at(r)/(r-12) for r in nodes)
            trials += 1
    print(trials, "exact polynomial extrapolations")


if __name__ == '__main__':
    check()
