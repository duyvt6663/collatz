"""Exact margin checks and finite product tests for Affine-grid.md.

Python 3.9+, standard library. Integer and Fraction operations only.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

A = Q(".00848")
E = Q(".008481")
R = Q("3.128")
D = Q(".99999")
F = Q(".3623")
U = Q(".58496")
LO = Q(".584962")
HI = Q(".584963")
K0 = 10**8
H0 = 10**9


def ln_unit(x):
    """Geometric remainder for ln(x), 1 <= x <= 2."""
    x = Q(x)
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**i / i for i in range(1, 52, 2))
    return lo, lo + 2 * z**53 / (53 * (1 - z * z))


def binary(x):
    x, shift = Q(x), 0
    assert x >= 1
    while x >= 2:
        x /= 2
        shift += 1
    low, high = ln_unit(x)
    a, b = ln_unit(2)
    return shift + low / b, shift + high / a


def upward(x):
    """Round up to a 10^-12 grid so the final sum stays small."""
    return Q(-((-x * 10**12) // 1), 10**12)


def show(x):
    return f"{x.numerator}/{x.denominator}"


def margins():
    lo, hi = binary(3)
    assert LO + Q(2, K0) < lo - 1 < hi - 1 < HI - Q(2, K0)
    assert 2 * hi < Q("3.17")
    assert K0 * H0 == 10**17
    assert all((t * K0).denominator == 1 for t in [D, F, R])
    assert 0 < F < D < 1 and D > Q(1, 2)
    assert 0 < A < E and A * (1 + 2 * R) < Q(".062")
    assert A * 128 > 1
    assert 2 * A * Q(".062") / K0 + Q(1, H0) < E - A
    assert U - Q("3.17") * 3 * E > 0
    # A product uses at most 3 error terms and the grouping factor is <= 27.
    assert 3 * 27 * 9**2 * 3 < 2**16
    assert Q(16 + 3 * 4, H0) < Q(".000001")
    G = 4 * D - F - R
    B = Q(1, 4) + 2 * D - D**2 + 3 * (D - F) - D**2 + F**2 + R**2 - D**2
    surplus = U * G - Q("3.17") * E * B - Q(".000001") * (R - D)
    assert surplus > Q(".00027")
    print("Record surplus", show(surplus))
    assert (LO - HI * D) * K0 > 400
    assert (LO - U) * H0 - LO > 6
    assert 6 * Q(1, 2**6 - 1) < Q(1, 2)
    assert U + Q("3.17") * 2 * E * D + Q(".000001") + Q(1, H0) < 1
    assert (400 - 1) * H0 > 2
    assert 2 * E * (3 * (R + Q(1, K0)) + D) + Q(1, H0) < Q(".18")
    assert Q(".18") * (2 + HI) < Q(".47")
    gap = R - (1 + HI) * D - 3 * HI + LO * F
    assert gap > Q(".000095") and gap * K0 > 4
    assert 3 * HI - LO * F > 2 * HI and U + Q(".47") + Q(12, H0) < 3
    print("Integer size gap", show(gap))
    # Convex integrand. The trapezoid sum bounds the integral from above.
    n = 128
    heights = []
    for i in range(n + 1):
        t = R * i / n
        y = binary(1 / (A * (1 + 2 * t)))[1] / (1 + t)
        heights.append(upward(y))
    integral = upward(R / n * (sum(heights) - (heights[0] + heights[-1]) / 2))
    c = ln_unit(2)[0] / (2 * integral)
    assert integral < Q("7.54918")
    assert c > Q(".045908")
    assert Q(".045908") * lo > Q(".07276")
    old = 1 / (2 * binary(53)[0] * binary(Q("3.8989"))[0])
    assert c / old - 1 > Q(".0324")
    print("Upper bound on integral", show(integral))
    print("Coefficient lower bound, in trillionths", int(c * 10**12))
    print("Escape cutoff threshold lower bound, in trillionths", int(c * lo * 10**12))


def ceil(x):
    return -((-x) // 1)


def grid(x):
    return E * (1 + 2 * x)


def compensator(j, x):
    return E * max(0, j - 2 * x)


def record(x):
    return 2 * E * x


def identities():
    """Stress all three rows at scaled dimensions, including signed offsets."""
    rng = Random(619001)
    counts = Counter()
    for K in (3, 5, 7):
        for h in map(Q, ("145/2", "341/3", "577/4", "1705/7")):
            indices = list(range(int(R * K) + 1))
            dates = [int(h * i) for i in indices]
            eps = [int(h * grid(Q(i, K))) for i in indices]
            powers = [rng.randrange(-eps[i], eps[i] + 1) for i in indices]
            powers[0] = eps[0]
            for j in (1, 2, 3):
                for i in range(int(D * K) + 1):
                    if j == 3 and i < F * K:
                        continue
                    c = ceil(h * compensator(j, Q(i, K)))
                    for idx in product(indices, repeat=j):
                        r = i + sum(idx)
                        ell = int(h * r) - int(h * i) - sum(dates[v] for v in idx)
                        q = ceil(h * record(Q(r, K)))
                        assert 0 <= ell <= j
                        assert c + q >= sum(eps[v] for v in idx)
                        e = sum(powers[v] for v in idx)
                        factor = 8 * Q(3, 2) ** ell
                        value = factor * (6 ** (c + q)) * Q(2, 3) ** e
                        assert factor in (8, 12, 18, 27)
                        assert value.denominator == 1 and value <= 27 * 9 ** (c + q)
                        assert e + int(h * r) - ell == int(h * i) + sum(
                            dates[v] + powers[v] for v in idx
                        )
                        counts[j, ell] += 1
    assert len(counts) == 9
    print("Scaled product checks", sum(counts.values()))
    print("By row and carry", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    margins()
    identities()
