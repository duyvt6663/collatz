"""Outward rational bounds. Uses no numerical library or floating-point tests."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial as fac, isqrt


def at(x, n):
    return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(n + 1))


def ln(x, n=90):
    z = (F(x) - 1) / (F(x) + 1)
    v = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(n))
    return v, v + 2 * z ** (2 * n + 1) / ((2 * n + 1) * (1 - z * z))


def root(x):
    n = 10**48
    return F(isqrt(x.numerator * n * n // x.denominator), n)


def enclosure(x, y):
    scale = 10**46
    return F(x * scale // 1, scale), F(y * scale // 1 + 1, scale)


pl, ph = enclosure(
    16 * at(F(1, 5), 35) - 4 * at(F(1, 239), 12),
    16 * at(F(1, 5), 36) - 4 * at(F(1, 239), 11),
)
l2, u2 = ln(2)
al, ah = enclosure(ln(3)[0] / u2, ln(3)[1] / l2)
ml, mh = 1 - ah / 2, 1 - al / 2


# Direct enclosure of erf(sqrt(mu)*x) by integrated Taylor bounds.
def poly(z, n):
    return sum((-z) ** j / (fac(j) * (2 * j + 1)) for j in range(n + 1))


def cut(x):
    return F((x * 10**44).__floor__(), 10**44)


@lru_cache(None)
def S(x):
    assert 0 <= x <= 3
    a = 2 * root(ml / ph) * x * poly(ml * x * x, 45)
    b = 2 * (root(mh / pl) + F(1, 10**48)) * x * poly(mh * x * x, 44)
    return cut(a), cut(b) + F(1, 10**44)


@lru_cache(None)
def C(x):
    a, b = S(x)
    return 1 - b, 1 - a


def prod(a, b):
    return a[0] * b[0], a[1] * b[1]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[1], a[1] - b[0]


def pos(a):
    assert a[0] <= a[1] and a[0] <= 1 and a[1] >= 0
    return max(0, a[0]), min(1, a[1])


@lru_cache(None)
def pf(z):
    assert len(z) % 2 == 0
    if not z:
        return (F(1), F(1))
    v = (F(0), F(0))
    for j in range(1, len(z)):
        pairfactor = C(z[j] - z[0])
        assert pairfactor[0] > 0
        term = prod(pairfactor, pf(z[1:j] + z[j + 1 :]))
        v = (add if j % 2 else minus)(v, term)
    return pos(v)


def groups(g):
    # Join the indicated intervals, exclude every extra join.
    out = F(0), F(0)
    for mask in range(1 << (len(g) - 1)):
        z = []
        a, b = g[0]
        for i, (s, t) in enumerate(g[1:]):
            if (mask >> i) & 1:
                b = t
            else:
                if a != b:
                    z.extend((a, b))
                a, b = s, t
        if a != b:
            z.extend((a, b))
        out = (minus if mask.bit_count() % 2 else add)(out, pf(tuple(z)))
    return pos(out)


a, b, z, c, d = F(1), F("1.23662"), F(14, 11), F(2), F("2.49848")
ap, bp, cp, dp = ((v + z) / 2 for v in (a, b, c, d))


def distinct(*x):
    assert sorted(set(x)) == list(x)
    return groups([(v, v) for v in x])


def ratio(A, B):
    assert B[0] > 0
    return A[0] / B[1], A[1] / B[0]


def compare(delta):
    w = z + 7 * delta / 11
    return ratio(distinct(a, b, w, c, d), distinct(ap, bp, w, cp, dp))


D1 = distinct(a, b, z, c, d)
Dhalf = distinct(ap, bp, z, cp, dp)
D7 = distinct(ap, bp, z, cp, dp, c, d)
part = [(a, ap), (b, bp), (z, z), (cp, c)]
P = groups(part + [(d, d)])
Pplus = groups(part + [(2 * c - dp, d)])


def spread(rho, step):
    # The gap bound applies to each successive difference.
    return distinct(*(rho * x + i * step for i, x in enumerate((a, b, z, c, d))))


def inside(interval, low, high):
    assert F(low) < interval[0] <= interval[1] < F(high)


def broaden(intervals, eps):
    # Joining both endpoints forces all intermediate paths to join as well.
    return groups([(lo - eps / 2, hi + eps / 2) for lo, hi in intervals])


def displaced(vector):
    # One unit here is 10^(-8) in the limiting coordinates.
    points = (a, ap, b, bp, z, cp, dp, c, d)
    assert len(vector) == len(points)
    y = [x + F(i, 10**8) for i, x in zip(vector, points)]
    full = distinct(*(y[i] for i in (0, 2, 4, 7, 8)))
    half = distinct(*(y[i] for i in (1, 3, 4, 5, 6)))
    return ratio(full, half), F(2 * sum(i * i for i in vector), 10**16)


def check_rates():
    above, e_above = displaced((-50, 101, -136, 272, -155, -18, -45, 8, 21))
    below, e_below = displaced((190, -387, 518, -1039, 592, 67, 171, -31, -81))
    inside(above, "839.00056", "839.00057")
    inside(below, "837.99930", "837.99931")
    assert e_above == F("2.6412e-11") and e_below == F("3.85086e-10")
    eps = F(58, 10**7)
    low = ratio(spread(1, -eps), spread(F(1, 2), eps))
    inside(low, "838.00050", "838.00051")
    assert eps**2 - e_above == F("7.228e-12")
    print(
        "Cost of a strict upper crossing 2.6412e-11, lower crossing costs at least 3.364e-11"
    )


def check():
    check_rates()
    assert a < ap < b < bp < z < cp < dp < c < 2 * c - dp < d
    inside(compare(F(0)), "838.792576", "838.792577")
    eps = F(15, 10**7)
    lower = ratio(spread(1, -eps), spread(F(1, 2), eps))
    upper = ratio(spread(1, eps), spread(F(1, 2), -eps))
    inside(lower, "838.5876", "838.5877")
    inside(upper, "838.9975", "838.9976")
    inside(compare(F(51, 10**6)), "838.0013", "838.0014")
    inside(compare(F(52, 10**6)), "837.9858", "837.9859")
    print("Full/half limit in (838.792576, 838.792577)")
    print("Gap perturbations through 0.0000015 keep the ratio in (838.5876, 838.9976)")
    print("Zero low bits at 51 and 52 ppm of r give opposite sides of 838")
    inside(D7, "1.71639e-17", "1.71640e-17")
    inside(P, "4.13598e-9", "4.13599e-9")
    inside(Pplus, "4.69812e-10", "4.69813e-10")
    assert ratio(D7, D1)[1] < 4 * F("2.30e-11")
    assert ratio(D7, Dhalf)[1] < 4 * F("1.93e-8")
    assert ratio(P, D1)[0] > F("0.02212729")
    assert ratio(D7, P)[1] * 960_000_000 < 4
    assert ratio(Pplus, D7)[0] * 4 > 109_000_000
    wider = distinct(*(x + i * eps for i, x in enumerate((ap, bp, z, cp, dp, c, d))))
    smaller = broaden(part + [(d, d)], eps)
    smaller_plus = broaden(part + [(2 * c - dp, d)], eps)
    assert ratio(wider, smaller)[1] * 960_000_000 < 4
    assert ratio(smaller_plus, wider)[0] * 4 > 109_000_000
    print("Joint/partial upper < 1/960000000 and reflected/joint lower > 109000000")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
