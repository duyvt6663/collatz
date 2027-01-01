"""Finite integer and rational checks for the unshifted reversal bounds."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path


def shortcut(x):
    return (3*x+1)//2 if x % 2 else x//2


def weight(values, g, h, n):
    """Direct traversal with a common high quotient already inserted."""
    for _ in range(n):
        if min(g, h) == 0:
            return 0
        x, y, z = values
        g, h = g + y%2 - x%2, h + z%2 - y%2
        values = tuple(map(shortcut, values))
    return g*h


def tree(values, ranks, n):
    """Work in rank order until a tie, using the next shared digit."""
    a, b, c = ranks
    g, h = b-a, c-b
    if min(g, h) == 0 or n == 0:
        return g*h
    total = 0
    for digit in (0, 1):
        u = [x + digit*3**i for x, i in zip(values, ranks)]
        v = tuple(i+x%2 for x, i in zip(u, ranks))
        total += tree(tuple(map(shortcut, u)), v, n-1)
    assert total <= (g*h << n)
    return total


def lifts():
    tests = 0
    for x, y, z in product(range(1, 5), repeat=3):
        for g, h in product((1, 2, 3), repeat=2):
            a = (x+y+z) % 3
            ranks = a, a+g, a+g+h
            values = x, y, z
            for n in (1, 4, 8):
                direct = sum(weight(tuple(v+q*3**i for v, i in zip(values, ranks)),
                                    g, h, n) for q in range(2**n))
                assert direct == tree(values, ranks, n) <= (g*h << n)
                tests += 1
    print(tests, "triple sums checked by direct lifts and digit recursion")


def certificates():
    base = run_path(str(Path(__file__).resolve().with_name("constants.py")))
    distinct, ratio, minus = (base[k] for k in ("distinct", "ratio", "minus"))
    nominal = [base[k] for k in ("a", "b", "z", "c", "d")]
    ppm = F(1, 10**6)
    pad = F("5.216") * ppm
    assert pad**2 > F("2.72e-11")
    # Enclose sqrt(mu/pi)*mu/2, the cubic coefficient for three paths.
    assert base["mh"]**3 < 4*base["pl"]*F(".027")**2
    interior = F(48, 3)*F(".027")*(101*ppm)**3
    assert interior < F("4.46e-13")

    def shifted(t, gap):
        return [x + (i-3 if gap else int(i < 4))*pad*t
                for i, x in enumerate(nominal)]

    def bounds(width):
        length = F(width)*ppm

        def net(t):
            *left, last = shifted(t, False)
            full = distinct(*left, last)
            return ratio(minus(full, distinct(*left, last-length)), full)

        def survival(t):
            *left, last = shifted(t, True)
            return (distinct(*left, last), distinct(*left, last-length, last),
                    distinct(*left))

        lo, hi = survival(-1), survival(1)
        assert ratio(hi[2], lo[0])[1] < 48
        a, b = net(-1)[0]/ppm, net(1)[1]/ppm
        c, d = ratio(lo[1], hi[0])[0]/ppm, ratio(hi[1], lo[0])[1]/ppm
        assert 0 < a <= b and 0 < c <= d
        return a, b, c, d

    def outward(x, upper=False):
        m = x*10**9
        n = -((-m)//1) if upper else m//1
        return f"{n//10**9}.{n%10**9:09d}"

    print("width, net lower/upper, six lower/upper, geometric upper (ppm)")
    full, short, long = rows = [bounds(w) for w in ("101", "100.337", "100.4904")]
    for w, (a, b, c, d) in zip(("101", "100.337", "100.4904"), rows):
        print(w, outward(a), outward(b, True), outward(c), outward(d, True),
              outward(b+d, True))
    assert full[0] > F("402.02848") and full[1]+full[3] < F("402.642506")
    assert short[1]+short[3] < F("399.999745")
    assert long[0] > F("400.00028")
    # Same unknown permanent-miss mass at both widths.
    assert full[2] > short[3]
    left = full[0] - short[1] - interior/ppm
    right = full[1] - short[0] + full[3] - short[2] + interior/ppm
    assert F("2.63243") < left < right < F("2.64979")
    print("full minus short (ppm)", outward(left), outward(right, True))
    print("All finite comparisons passed. Limit and meeting inputs are separate.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    lifts()
    certificates()
