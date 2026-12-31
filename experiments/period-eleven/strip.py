"""Integer replays for the single-date reversal profile. Python 3.10+."""

from fractions import Fraction
from itertools import product
from math import comb, factorial


def energy(x):
    return (x[-1]-x[0])**2 - sum((v-u)**2 for u, v in zip(x, x[1:]))


def deletion():
    count = 0
    for n in range(2, 8):
        for gaps in product((1, 2), repeat=n-1):
            x = [0]
            for g in gaps:
                x.append(x[-1]+g)
            for bits in product((0, 1), repeat=n):
                left = [v+b for v, b in zip(x, bits)]
                right = [v+1-b for v, b in zip(x, bits)]
                for y in (left, right):
                    assert y == sorted(y)
                    assert energy(y) == energy(sorted(set(y)))
                assert energy(left)+energy(right) <= 2*energy(x)
                count += 1
    print(count, "ordered two-child inequalities with deletion")


def gaps(n):
    def advance(x):
        total = 0
        for _ in range(n):
            b = x % 2
            total += b
            x = (3**b*x+b)//2
        return total

    return [1+advance(3*x)-advance(x) for x in range(1 << n)]


def forecast():
    values = [gaps(i) for i in range(14)]
    tests = 0
    for t, full in enumerate(values):
        assert sum(full) == 1 << t
        for d in range(t+1):
            short = values[d]
            error = 0
            for u, g in enumerate(full):
                prediction = short[u % (1 << d)] >= 0
                error += max(-g if prediction else g, 0)
            assert error == (sum(map(abs, full)) -
                             (sum(map(abs, short)) << (t-d)))//2
            tests += len(full)
    print(tests, "common prefix comparisons in the sign-cost identities")


def smoothing():
    # Compute the unnormalized finite binomial differences three ways.
    # All test labels are synthetic and all counts are integers.
    count = 0
    for n in (1, 2, 5, 8, 13):
        w = [comb(n, i) for i in range(n+1)]

        def coeff(i):
            return w[i] if 0 <= i <= n else 0

        for signs in product((0, 1), repeat=5):
            def z(i):
                return signs[(2*i+i//3) % 5]

            for a, b in product(range(6), repeat=2):
                for j in (-4, 0, 5):
                    direct = sum(v*(z(j+h+b)-z(j+h+a)) for h, v in enumerate(w))
                    common = sum((coeff(h-b)-coeff(h-a))*z(j+h)
                                 for h in range(n+6))
                    telescope = sum(coeff(i-j-t)*(z(i+1)-z(i))
                                    for i in range(j, j+n+6)
                                    for t in range(min(a,b), max(a,b)))
                    assert direct == common == (1 if b >= a else -1)*telescope
                    count += 1
    print(count, "signed convolution and common-index identities")


def window():
    # A_400 > 2.6125 is the separate pruned-tree certificate in rows.py.
    # 3^5 < 2^8 implies mu > 1/5. Bound exp(10) from below.
    assert 3**5 < 2**8
    exp_lower = sum(Fraction(10**j, factorial(j)) for j in range(24))
    assert exp_lower > 20000
    assert Fraction("0.5375")*(1-2/exp_lower) > Fraction("0.5374")
    print("5 sqrt(P) radius keeps enough binomial mass for 0.5374 M")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    deletion()
    forecast()
    smoothing()
    window()
