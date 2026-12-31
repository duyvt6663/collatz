"""Rational bounds for the last full-probe deadline in the two-width test."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, factorial
from pathlib import Path
import runpy

# Run with -I, loading only the sibling calculation at its resolved location.
base = runpy.run_path(str(Path(__file__).resolve().with_name("constants.py")))
a, ap, b, bp, z, cp, dp, c, d = (
    base[k] for k in ("a", "ap", "b", "bp", "z", "cp", "dp", "c", "d")
)
distinct = base["distinct"]
SCALE = 10**100


def iv(x):
    x = F(x) * SCALE
    return x // 1, -(-x // 1)


def widen(x, n):
    return x[0] - n, x[1] + n


def rational(x):
    return F(x[0], SCALE), F(x[1], SCALE)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def div(x, n):
    assert n > 0
    return x[0] // n, -((-x[1]) // n)


def prod(x, y):
    u, v = x
    low, high = y
    terms = u * low, u * high, v * low, v * high
    return min(terms) // SCALE, -((-max(terms)) // SCALE)


def root(x):
    assert x[0] >= 0
    return isqrt(x[0] * SCALE), isqrt(x[1] * SCALE) + 1


def quot(x, y):
    assert y[0] > 0 and x[0] >= 0
    return x[0] * SCALE // y[1], -((-x[1] * SCALE) // y[0])


def enclose(x, y):
    assert x <= y
    return iv(x)[0], iv(y)[1]


def parameters():
    log = base["ln"]
    lo2, hi2 = log(2, 190)
    lo3, hi3 = log(3, 190)
    alpha = enclose(lo3 / hi2, hi3 / lo2)
    mu = sub(iv(1), div(alpha, 2))
    at = base["at"]
    pi = enclose(
        16 * at(F(1, 5), 79) - 4 * at(F(1, 239), 26),
        16 * at(F(1, 5), 80) - 4 * at(F(1, 239), 25),
    )
    assert 0 < mu[0] < mu[1] < iv(F(21, 100))[0] and pi[0] > iv(3)[1]
    return mu, pi, quot(alpha, mu)


MU, PI, TIME = parameters()
ROOTMU = root(MU)
DENSITY = root(quot(prod(iv(2), MU), PI))
TWO_OVER_ROOTPI = quot(iv(2), root(PI))
ONE = iv(1)
ZERO = iv(0)


def exp_neg(x):
    # In this helper 0 <= x <= 1. The next term is below one lattice unit.
    assert 0 <= x[0] <= x[1] <= SCALE
    term = total = ONE
    for i in range(1, 101):
        term = div(prod(term, x), i)
        total = (sub if i % 2 else add)(total, term)
    return widen(total, 1)


def erf_small(x):
    assert 0 <= x[0] <= x[1] <= SCALE
    x2 = prod(x, x)
    term = total = ONE
    for i in range(1, 101):
        term = div(prod(term, x2), i)
        total = (sub if i % 2 else add)(total, div(term, 2 * i + 1))
    return prod(prod(TWO_OVER_ROOTPI, x), widen(total, 1))


# Bounds on the coefficients omitted at degree 640. See the accompanying proof.
TAIL = SCALE // 10**62
N = 640


@lru_cache(None)
def cdf(x, T):
    # Integrate the density from its mean up to T.
    length = T - x
    assert 0 <= length <= 8
    s = iv(length)
    k = prod(prod(iv(2), MU), prod(s, s))
    term = total = ONE
    for j in range(1, N // 2 + 1):
        term = div(prod(k, term), j)
        total = (sub if j % 2 else add)(total, div(term, 2 * j + 1))
    return widen(add(div(ONE, 2), prod(prod(s, DENSITY), total)), TAIL)


@lru_cache(None)
def pair(x, y, T):
    # Integrate F_x f_y - F_y f_x from the midpoint, with its value
    # there recovered by reflecting both variables across the midpoint.
    h = (y - x) / 2
    length = T - (x + y) / 2
    assert 0 < h < 1 and 0 <= length <= 8
    s, u = iv(length), iv(h)
    diff = erf_small(prod(root(prod(iv(2), MU)), u))
    whole = erf_small(prod(ROOTMU, iv(y - x)))
    result = div(sub(whole, diff), 2)
    f = prod(DENSITY, exp_neg(prod(prod(iv(2), MU), prod(u, u))))
    X = prod(div(add(ONE, diff), 2), f)
    Y = prod(div(sub(ONE, diff), 2), f)
    Z = prod(f, f)
    oldX = oldY = oldZ = ZERO
    k = prod(iv(4), MU)
    b1 = prod(prod(k, s), u)
    b2 = prod(k, prod(s, s))
    double = add(b2, b2)
    for n in range(1, N + 1):
        result = add(result, div(prod(s, sub(X, Y)), n))
        t = prod(s, Z)
        X, oldX = div(sub(add(t, prod(b1, X)), prod(b2, oldX)), n), X
        Y, oldY = div(sub(sub(t, prod(b1, Y)), prod(b2, oldY)), n), Y
        Z, oldZ = div(sub(ZERO, prod(double, oldZ)), n), Z
    return widen(result, TAIL)


def pf(points, T):
    if not points:
        return ONE
    out = ZERO
    for i in range(1, len(points)):
        y = points[i]
        q = cdf(points[0], T) if y is None else pair(points[0], y, T)
        out = (add if i % 2 else sub)(
            out, prod(q, pf(points[1:i] + points[i + 1 :], T))
        )
    return out


def killed(points, T):
    assert all(x < y for x, y in zip(points, points[1:]))
    num = rational(pf(tuple(points) + (None,), F(T)))
    assert num[0] > 0 and num[0] <= num[1] <= 1
    return num


def probabilities(T, x=(0,) * 9):
    y = [u + dx for u, dx in zip((a, ap, b, bp, z, cp, dp, c, d), x)]
    f = killed([y[i] for i in (0, 2, 4, 7, 8)], T)
    h = distinct(*(y[i] for i in (1, 3, 4, 5, 6)))
    return f, h


vector = (-120, 244, -326, 655, -373, -42, -108, 20, 51)


def displacement(k):
    return [F(k * i, 10**12) for i in vector]


def test_endpoint(T, k, mid, hit):
    # Cauchy in nine variables and log concavity of each survival probability.
    h = F("0.0000263")
    f, beta = probabilities(T)
    ratio = base["ratio"](f, beta)
    base["inside"](ratio, mid[0], mid[1])
    energy = F(0)
    for i in range(9):
        delta = [h * int(i == j) for j in range(9)]
        fp, bp = probabilities(T, delta)
        fn, bn = probabilities(T, [-x for x in delta])
        # Negative log of the two opposite directional ratios is <= 1/u-1.
        A = f[1] * beta[1]
        bound = max(0, A / (fp[0] * bn[0]) - 1, A / (fn[0] * bp[0]) - 1) / h
        energy += bound**2
    assert energy < F("68.311") ** 2
    x = displacement(k)
    norm2 = sum(u * u for u in x)
    f1, b1 = probabilities(T, x)
    r1 = base["ratio"](f1, b1)
    base["inside"](r1, hit[0], hit[1])
    # Exclude the opposite sign on a strictly larger cost ball.
    bigger = norm2 + F("1e-14")
    assert 9 * bigger < h**2
    if k < 0:
        assert r1[1] < 838
        margin = 839 - ratio[1]
    else:
        assert r1[0] > 839
        margin = ratio[0] - 838
    assert margin > 0 and (margin / 839) ** 2 > energy * bigger
    print(f"T = {T}: ratio in {mid}, witness in {hit}, opposite rate gap > 2e-14")
    return ratio


def check():
    assert factorial(101) > SCALE
    # On the complex disk of radius two both integrated functions are
    # bounded by 10^120. Terms omitted past degree 640 cost < 10^(-62).
    assert 2 * F(21, 100) * 17**2 < 122
    assert F("2.72") ** 122 < 10**54
    assert 1 + 2 * 2 * 8 * 20 * 10**108 < 10**120
    assert 10**120 * 10**62 < 2**N
    t0 = F("7.1374")
    t1 = F("7.1385")
    r0 = test_endpoint(
        t0, -9987, ("838.499219", "838.499220"), ("837.999922", "837.999923")
    )
    r1 = test_endpoint(
        t1, 9983, ("838.500455", "838.500456"), ("839.000124", "839.000125")
    )
    assert base["ratio"](*probabilities(t0, displacement(10100)))[0] > 839
    assert base["ratio"](*probabilities(t1, displacement(-10100)))[1] < 838
    assert 2 * sum(x * x for x in displacement(10100)) < F("2e-10")
    assert F("1.48e-10") * F(1, 2) * F("68.311") ** 2 < (F(".499") / 839) ** 2
    low, high = rational(TIME)
    assert F("54.5132") < low * t0 < high * t1 < F("54.5217")
    assert (r1[1] - r0[0]) * 10**6 < F("1.48") * r0[0]
    print(
        "Switch coefficient between 54.5132 and 54.5217, added fraction below 1.48 ppm"
    )
    return r0, r1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
