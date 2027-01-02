"""Direct integer replay for three pairs of shared Collatz destinations."""

from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path


E, D = 1920, 8124
FIRST = (0, 45, 84)
OFFSETS = range(-3, 5)
BASE = Random(15809).getrandbits(E) + (Random(53).getrandbits(30000) << E)
Q = Fraction("0.5374")
THRESHOLD = int(8 * Q)


def advance(x, t):
    count = 0
    for _ in range(t):
        if x & 1:
            x = 3 * x + 1
            count += 1
        x >>= 1
    return x, count


def audit():
    assert (BASE >> D) * 2**D > 12 * 3**D
    assert THRESHOLD == 4
    rows = [{3**j * BASE + i for i in OFFSETS} for j in range(103)]
    tags = {}
    for j, row in enumerate(rows):
        for x in row:
            z, n = advance(x, E)
            assert x not in tags
            tags[x] = (j + n, z)
    ordered = sorted(set(tags.values()))
    ranks = [a for a, _ in ordered]
    print(len(tags), "starts, ranks", ranks)
    assert ranks == [929, 973, 1032, 1060]
    assert sorted(set(z for _, z in ordered)) == [z for _, z in ordered]

    def table(i, trim):
        start = FIRST[i] + trim
        stop = FIRST[i] + 18 - trim
        group = {tags[x] for j in range(start, stop + 1) for x in rows[j]}
        assert group == set(ordered[i:i+2])
        edges = [(tags[u], tags[3*u]) for j in range(start, stop)
                 for u in rows[j] if 3*u in rows[j+1]]
        assert len(edges) == 3 * (stop - start)
        return sum(x < y for x, y in edges), sum(x > y for x, y in edges)

    full = [table(i, 0) for i in range(3)]
    inner = [table(i, 2) for i in range(3)]
    print("full", full, "inner", inner)
    assert full == [(5, 5), (5, 6), (8, 6)]
    assert inner == [(5, 4), (5, 4), (7, 4)]

    best = (0, 0)
    for colors in product([0, 1], repeat=4):
        def passes(data):
            return [int((a if x > y else b if y > x else 0) > THRESHOLD)
                    for (a, b), x, y in zip(data, colors[:-1], colors[1:], strict=True)]
        wide, narrow = passes(full), passes(inner)
        assert sum(narrow[:2]) <= 1 and sum(narrow[1:]) <= 1
        assert 2 * sum(narrow) + colors[-1] == sum(wide) + colors[0]
        best = max(best, (sum(wide), sum(narrow)))
    assert best == (3, 2)
    print("16 colorings, simultaneous best", best)

    dest = set()
    for r, state in ordered:
        z, h = advance(state, D-E)
        dest.add((r+h, z))
    assert len(dest) == 1 and next(iter(dest))[0] == 4084
    assert len({advance(z, 8117-E)[0] for _, z in ordered}) > 1
    assert len({advance(z, 8118-E)[0] for _, z in ordered}) == 1
    print("first common age 8118, rank at", D, "is 4084")
    for delta in (1, 17):
        for r, state in ordered:
            z, h = advance(state + 2**(D-E)*3**r*delta, D-E)
            assert z == next(iter(dest))[1] + 3**4084*delta and r+h == 4084
    assert (Fraction("2.6125") - 1) * Fraction("0.99990") > 3 * Q
    print("shifted continuations and lower margin checked")


def winner_margins():
    # Same enclosure method as reversals.py. Use only single-point terms.
    base = run_path(str(Path(__file__).with_name("constants.py")))
    distinct, ratio, minus = (base[k] for k in ("distinct", "ratio", "minus"))
    nominal = [base[k] for k in ("a", "b", "z", "c", "d")]
    pad = Fraction("5.216e-6")
    assert pad**2 > Fraction("2.72e-11")

    def side(t, a):
        *b, d = [x + int(i < 4)*t*pad for i, x in enumerate(nominal)]
        full = distinct(*b, d)
        net = ratio(minus(full, distinct(*b, d-a)), full)
        *b, d = [x + (i-3)*t*pad for i, x in enumerate(nominal)]
        return net, distinct(*b), distinct(*b, d), distinct(*b, d-a, d)

    left = Fraction("101e-6")
    right = Fraction("100.337e-6")
    net_l, _, five_lo, six_lo = side(-1, left)
    net_r, four_hi, five_hi, six_hi = side(1, right)
    assert ratio(four_hi, five_lo)[1] < 48
    assert ratio(six_lo, five_hi)[0] > ratio(six_hi, five_lo)[1]
    assert net_l[0] > Fraction("402.028487443e-6")
    assert net_r[1] < Fraction("399.396055075e-6")
    assert 4 * base["mh"]**3 < 9 * base["pl"] * Fraction(".036")**2
    bound = 12 * Fraction(".036") * (left-right)**3
    assert bound == Fraction("1.25899594704e-19") < Fraction("1.26e-19")
    assert net_l[0] - net_r[1] - bound > Fraction("2.632432e-6")
    print("Rational comparisons for (9) and the single change passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    audit()
    winner_margins()
