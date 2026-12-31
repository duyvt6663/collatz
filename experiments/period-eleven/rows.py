"""Certified lower counts by pruning the binary prefix tree. Standard library only."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def advance(x, d):
    count = 0
    for _ in range(d):
        count += x % 2
        x = step(x)
    return x, count


def state(x, y, g):
    return g, 3 ** max(-g, 0) * y - 3 ** max(g, 0) * x


def direct(b, d):
    x, i = advance(b, d)
    y, j = advance(3 * b, d)
    return state(x, y, 1 + j - i)


@lru_cache(maxsize=60000)
def children(g, c):
    """The coordinate with the smaller slope may be represented by either bit."""
    out = []
    for bit in (0, 1):
        if g >= 0:
            x, y = bit, 3**g * bit + c
        else:
            x, y = 3 ** (-g) * bit - c, bit
        h = g + y % 2 - x % 2
        out.append(state(step(x), step(y), h))
    i, j = (a for a, _ in out)
    assert i + j == 2 * g
    assert max(i, 0) + max(j, 0) == 2 * max(g, 0) + (g == 0 and c % 2)
    return tuple(out)


def small():
    for d in range(14):
        for b in range(2**d):
            expected = [direct(u, d + 1) for u in (b, b + 2**d)]
            assert sorted(expected) == sorted(children(*direct(b, d)))
    for d in range(1, 9):
        m = 2**d
        for a in range(13, 19):
            for trit in range(3):
                for i in range(m):
                    u = a * m + 1 - m // 2 + i
                    q, index = divmod(3 * i + 2 - trit, m)
                    y = 3 * a * m + trit + 1 - m // 2 + index
                    assert y == 3 * u + (1 - q) * m and q in (0, 1, 2)
                    assert advance(y, d)[1] == advance(3 * u, d)[1]
    print("16383 binary child pairs and 9180 row images checked")


def prune(depth=400, limit=15000):
    """Freeze discarded words at current gap. Retained future gains are nonnegative."""
    live = Counter({(1, 0): 1})
    bound = 1
    frozen_pos = frozen_neg = frozen_n = 0
    for t in range(1, depth + 1):
        bound = 2 * bound + sum(n for (g, c), n in live.items() if g == 0 and c % 2)
        nxt = Counter()
        for key, n in live.items():
            for new in children(*key):
                nxt[new] += n
        frozen_n = 2 * frozen_n + nxt.pop((0, 0), 0)
        frozen_pos *= 2
        frozen_neg *= 2
        # Counter preserves insertion order when multiplicities tie.
        live = Counter(dict(nxt.most_common(limit)))
        for key, n in nxt.items():
            if key not in live:
                frozen_n += n
                frozen_pos += n * max(key[0], 0)
                frozen_neg += n * max(-key[0], 0)
        assert sum(live.values()) + frozen_n == 2**t
        assert bound == frozen_pos + sum(n * g for (g, _), n in live.items() if g > 0)
        assert bound - 2**t == frozen_neg - sum(
            n * g for (g, _), n in live.items() if g < 0
        )
    return bound


def check_chain():
    # A small integer test of staying inside the rows during exact multiplication.
    edges = 0
    for p in (10, 15, 25):
        m, d, k = 2**p, 3, 12 * p
        x = 2 ** (3 * k) + (17 ** (k + 1) % 2**k)
        for j in range(p, 3 * p):
            center = 3**j * x
            start = center >> k
            for i in range(2**d):
                u, c = start + i, center
                for t in range(1, p // 5 + 1):
                    u, c = 3 * u, 3 * c
                    offset = u - (c >> k)
                    assert 1 - m // 2 <= offset <= m // 2
                    assert (u - 3**t * (start + i)) % 2**d == 0
                    edges += 1
    print(edges, "unshifted edges inside the original rows")


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    small()
    check_chain()
    n = prune()
    lower = Fraction(n, 2**400)
    assert Fraction("2.6125") < lower < Fraction("2.6126")
    assert lower / 3 > Fraction("0.8708")
    assert (lower - 1) / 3 > Fraction("0.5375")
    print("Depth 400 positive-gap lower numerator over 2^400")
    print(n)
    print("Rates before smooth cutoff losses exceed 2.6125, 1.6125, 0.8708, 0.5375")


if __name__ == "__main__":
    main()
