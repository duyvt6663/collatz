"""Compare the Lean definitions with independent finite inverse recursions.

The tests use integer and rational arithmetic. Small horizons exercise the
choice of winners and ties, not the size of the asymptotic saving.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def constants():
    r = F(75, 128)
    assert 3**14 <= 4915200 == 2**23 * r
    assert F(5, 3) ** 23 <= 4915200 * F(2, 3) ** 9
    assert F(3**23, 2**38) <= r
    assert 6 * 38 <= 552 * (1 - r)
    assert 2**38 * r**50 < 1
    assert 2**38 * 552**50 < 940**50
    assert 2**114 <= 3**76
    assert 76 * 552 <= 110000 * (1 - r)
    print("PASS reciprocal tail, truncation and total variation constants")


@lru_cache(None)
def inverse(n, y):
    """Maximum multiplier and all its tied preimages."""
    if n == 0:
        return F(1), {y}
    a, starts = inverse(n - 1, 2 * y)
    if y % 3 == 2:
        b, odd_starts = inverse(n - 1, (2 * y - 1) // 3)
        if 3 * b > a:
            a, starts = 3 * b, odd_starts
        elif 3 * b == a:
            starts = starts | odd_starts
    return a / 2, starts


def forward(n, cut):
    best = defaultdict(F)
    winners = defaultdict(set)
    for x in range(1, cut + 1):
        y, k, weight = x, 0, F(1, x)
        for _ in range(n):
            if y % 2:
                weight *= F(3 * y, 3 * y + 1)
                k += 1
            y = step(y)
        assert weight == F(3**k, 2**n * y)
        if y > 3**n:
            continue
        if weight > best[y]:
            best[y], winners[y] = weight, {x}
        elif weight == best[y]:
            winners[y].add(x)
    return best, winners


def rows():
    cells = truncations = 0
    for n in range(7):
        best, winners = forward(n, 6**n)
        assert len(best) == 3**n
        for y in range(1, 3**n + 1):
            multiplier, starts = inverse(n, y)
            assert best[y] == multiplier / y and winners[y] == starts
            cells += 1
        # The same upper bound applies whether or not there are tied winners.
        for cut in (1, 2, 5, 19, 101):
            early, _ = forward(n, min(cut, 6**n))
            loss = sum(best.values()) - sum(early.values())
            tail = sum(best[y] for y in best if min(winners[y]) > cut)
            assert 0 <= loss <= tail
            assert cut * loss**50 <= 940**50
            truncations += 1
    print("PASS exact forward/inverse maxima", cells, "cutoff checks", truncations)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    constants()
    rows()
