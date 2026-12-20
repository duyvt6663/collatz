"""Exact arithmetic for the repeated-state obstruction in Component-mass.md."""

from fractions import Fraction as Q


def certificate():
    lower, upper = 65, 1024
    assert Q(3, 2) ** (lower + 6) <= Q(3, 2) * (1 << lower)
    assert Q(613, 1000) ** 2 > Q(3, 8)
    assert Q(354, 1000) ** 2 > Q(1, 8)
    factor = 2 * Q(967, 1000) ** 40
    assert factor**lower < Q(1, 64)
    success = Q(3, 4) ** 3 * (1 - Q(3, 2) ** -2) - Q(1, 64)
    assert success == Q(7, 32)
    mass = success / Q(9, 4) / 6
    assert mass == Q(7, 432) and mass > Q(1, 64)
    print("Lower bound coefficient", mass, "is larger than 1/64.")

    # p is the largest nonnegative power of three strictly smaller than 2^q.
    p = 1
    for q in range(1, 41 * upper + 1):
        two = 1 << q
        while 3 * p < two:
            p *= 3
        assert p < two < 3 * p
        assert q * two < 3 * (two - p) * (1 << lower)
    print("All periods through", 41 * upper, "checked at the common floor 2^65.")
    print("For", lower + 6, "<= f <=", upper + 6, "the forward test needs n >= f - 5.")


if __name__ == "__main__":
    certificate()
