"""Rational certificates for the late-gain exponent and the six-count interval."""

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import runpy

# Load the earlier outward-rounded Pfaffians from the sibling scripts.
clock = runpy.run_path(str(Path(__file__).resolve().with_name("cutoff.py")))
base = clock["base"]
distinct = base["distinct"]
ratio = base["ratio"]
inside = base["inside"]
POSITIONS = tuple(base[k] for k in ("a", "ap", "b", "bp", "z", "cp", "dp", "c", "d"))
FULL = (0, 2, 4, 7, 8)
HALF = (1, 3, 4, 5, 6)
V = (-1, 2, -3, 6, -3, 0, -1, 0, 0)
ZERO = (F(0),) * 9
P = tuple(
    F(i, 10**14)
    for i in (
        -49704472,
        101007597,
        -135169311,
        271378458,
        -154721360,
        -17470385,
        -44666684,
        8201445,
        21144712,
    )
)
LAMBDA = 18_827_423
ALPHA = F(474, 10**9)


def dot(x, y):
    assert len(x) == len(y)
    return sum(a * b for a, b in zip(x, y))


def sq(x):
    return dot(x, x)


def scale(k, x):
    return tuple(k * a for a in x)


@lru_cache(None)
def survival(x):
    y = tuple(a + b for a, b in zip(POSITIONS, x))
    assert len(x) == 9 and all(i < j for i, j in zip(y, y[1:]))
    return distinct(*(y[i] for i in FULL)), distinct(*(y[i] for i in HALF))


def error_squared(p, h, linear):
    """Upper log-ratio bound on the l1 ball, after subtracting a linear form."""
    f, b = survival(p)
    total = 0
    for i in range(9):
        bounds = [0]
        for sign in (-1, 1):
            shift = tuple(sign * h * int(i == j) for j in range(9))
            f_minus = survival(tuple(a - t for a, t in zip(p, shift)))[0]
            b_plus = survival(tuple(a + t for a, t in zip(p, shift)))[1]
            upper = (f[1] * b[1] / (f_minus[0] * b_plus[0]) - 1) / h
            bounds.append(upper - sign * linear[i])
        total += max(bounds) ** 2
    return total


def certify_rate():
    A, B = survival(P)
    R = ratio(A, B)
    assert R[0] > 839
    eps = R[1] / 839 - 1
    assert 0 < eps < F("8.45e-14")
    # Any minimizing x has length at most |P|.
    h = F("2.2e-5")
    assert 36 * sq(P) < h * h
    for next_radius in (F("9e-9"), F("1.06e-10")):
        err2 = error_squared(P, h, scale(LAMBDA, P))
        # lambda t^2/2 - err*t - eps is positive at next_radius.
        gap = LAMBDA * next_radius**2 / 2 - eps
        assert gap > 0 and gap**2 > err2 * next_radius**2
        h = 3 * next_radius
    for diff in (dot(P, V) - F("27.94247e-6"), F("27.94412e-6") - dot(P, V)):
        assert diff > 0 and diff**2 > sq(V) * F("1.06e-10") ** 2
    lower = 2 * sq(P) - 4 * (eps + err2 / (2 * LAMBDA)) / LAMBDA
    assert F("2.6268693599e-11") < lower < 2 * sq(P) < F("2.6268693618e-11")
    print("Rate in (2.6268693599, 2.6268693618) times 10^-11")


def certify_band():
    assert sum(V) == 0 and sq(V) == 60
    f0, b0 = survival(ZERO)
    need = 1 - ratio(f0, b0)[1] / 839
    h = F("1.12e-5")
    k = F("5.9")
    radius_sq = F("2.72e-11") / 2
    assert 9 * radius_sq < h**2
    err2 = error_squared(ZERO, h, scale(k, V))
    lo, hi = F("27.4e-6"), F("28.6e-6")
    assert need > k * lo and (need - k * lo) ** 2 > err2 * radius_sq
    assert sq(V) * radius_sq < hi**2
    assert 2 * lo**2 / sq(V) > F("2.50e-11")
    assert 2 * hi**2 / sq(V) > F("2.72e-11")
    # The lower reversal at the earlier date is more expensive.
    assert F("1.48e-10") > 2 * radius_sq
    print(
        "All upper reversals of cost at most 2.72e-11 have score/r in (27.4, 28.6) ppm"
    )


def certify_bias():
    x = scale(ALPHA, V)
    assert 2 * sq(x) == F("2.696112e-11") < F("2.7e-11")
    assert dot(V, x) == F("28.44e-6")
    a, b = survival(x)
    early, b0 = clock["probabilities"](F("7.1374"), x)
    assert b0 == b
    inside(ratio(early, b), "838.70832", "838.70833")
    inside(ratio(a, b), "839.001749", "839.001750")
    retained = base["minus"](a, (839 * b[0], 839 * b[1]))
    extra = base["minus"](a, early)
    inside(ratio(retained, extra), "0.00596322", "0.00596323")
    assert ratio(retained, extra)[0] > F(1, 168)
    assert 600 * a[0] > 503401 * b[1]
    y = scale(F(470, 10**9), V)
    inside(ratio(*survival(y)), "838.9999841", "838.9999842")
    print(
        "At the specified six-count tilt, retained fraction in (0.00596322, 0.00596323)"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    certify_rate()
    certify_band()
    certify_bias()
