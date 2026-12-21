"""Small modular checks of the determinant and coefficient bounds."""

from fractions import Fraction as Q
from itertools import permutations
from math import factorial, prod


def vp(x, p):
    assert x
    if isinstance(x, Q):
        return vp(x.numerator, p) - vp(x.denominator, p)
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def det(rows):
    n = len(rows)
    total = 0
    for a in permutations(range(n)):
        inversions = sum(i > j and a[i] < a[j] for i in range(n) for j in range(i))
        total += (-1)**inversions * prod(rows[i][a[i]] for i in range(n))
    return total


def power(x, n, modulus):
    return pow(x.numerator * pow(x.denominator, -1, modulus), n, modulus)


def main():
    count = 0
    for p in (5, 7, 11, 13, 17):
        modulus = p**300
        for h in (1, 2, 7):
            f, w = 9 * 3**h, 8 * 2**h
            alpha = Q(f, w)
            bases = (1, alpha, f, alpha * f, alpha**2)
            for m in range(1, len(bases) + 1):
                e = m * (m - 1) // 2
                r = (p - 1) * p**(e + 2)
                u = [power(b, r, modulus) - 1 for b in bases[:m]]
                for k in ((0, 1, 2, 3, 4), (0, 1, p, p*p, p**3)):
                    rows = [[power(b, 2 + r * a, modulus) for b in bases[:m]] for a in k[:m]]
                    expected = sum(vp(k[i] - k[j], p) + vp(u[i] - u[j], p)
                                   for i in range(m) for j in range(i))
                    expected -= sum(vp(factorial(i), p) for i in range(m))
                    assert vp(det(rows) % modulus, p) == expected
                    count += 1
        M = 4 * 6 * 10 * 12 * 16
        c = vp(13, p) + vp((pow(3, 6 * M, modulus) - 1) % modulus, p)
        for J in (1, 28, 561):
            a = [13 * pow(3, 1 + 6 * 2**J * M * n, modulus) for n in (0, 1, p, p*p)]
            for i in range(1, len(a)):
                assert vp((a[i] - a[0]) % modulus, p) == c + i - 1
    print("Other primes:", count, "determinant checks")


if __name__ == "__main__":
    main()
