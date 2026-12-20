"""Integer and rational checks for Escape-mass.md. Python 3.9 or later."""

from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

grid = run_path(str(Path(__file__).with_name("check_grid.py")))
binary, outward = grid["binary"], grid["outward"]


def constants():
    a0, a1 = binary(3)
    # All three contributions to the high-input tail are <2^(.98h).
    assert 3**30 < 2**49
    assert Q(3, 2) ** 50 < 2**49
    assert Q(5, 2) ** 50 < 2**49 * Q(3, 2) ** 30
    assert (Q(2, 3) ** 8) * 8 < 1
    # .65*exp(ln(alpha)/ln(3)) < .99
    assert binary(a1)[1] / a0 < binary(Q(99, 65))[0] * grid["ln_unit"](2)[0]
    for bins, ratio in [(20, "6.185"), (53, "3.8989")]:
        l0, l1 = binary(bins)
        r0, r1 = binary(Q(ratio))
        lo, hi = a0 / (2 * l1 * r1), a1 / (2 * l0 * r0)
        print("alpha c for", bins, "bins", outward(lo, hi))
        if bins == 53:
            assert lo > Q(".07047853")
            print("alpha c - .07", outward(lo - Q(".07"), hi - Q(".07")))
            print(
                "full multiplier estimate at sigma=.99",
                outward(lo * Q(199, 10000), hi * Q(199, 10000)),
            )
    print("PASS  size and rate inequalities")


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def test():
    # Take both a row of maxima and the opposite tie/score choice. The
    # finite bound only needs distinct images. Include n>p as well.
    counts = Counter()
    for b in range(1, 13):
        for J in range(1, 6):
            p = (2**J - 1) * b
            lengths = [2**j * b for j in range(J)]
            assert sum(lengths) == p
            rhs = sum((1 + Q(1, 3**J)) ** k for k in lengths)
            tables = [{}, {}]
            for x in range(1, 2**b):
                y = x
                e = 0
                blocks = []
                for k in lengths:
                    assert y < 2**k
                    word = 0
                    for i in range(k):
                        if not y % 2:
                            word += 1 << i
                            e += 1
                        y = step(y)
                    blocks.append(word)
                evens = [bin(w).count("1") for w in blocks]
                assert e == sum(evens)
                counts["start profiles"] += 1
                if b + J & 1:
                    for _ in range(3):
                        y = step(y)
                for tab, key in zip(tables, [(e, x), (-e, -x)]):
                    if y not in tab or key < tab[y][0]:
                        tab[y] = key, e, blocks
            for tab in tables:
                lhs = 0
                for _, e, blocks in tab.values():
                    lhs += Q(1, 3**e)
                    evens = [bin(w).count("1") for w in blocks]
                    assert J * Q(1, 3**e) <= sum(Q(1, 3 ** (J * t)) for t in evens)
                assert J * lhs <= rhs
                for j in range(J):
                    assert len({entry[2][j] for entry in tab.values()}) == len(tab)
                    counts["injective block sets"] += 1
                for w in range(0, 6):
                    m = sum(e < J * (w + 1) for _, e, _ in tab.values())
                    assert m <= J * (2**J * b + 1) ** w
                    counts["count tests"] += 1
                counts["exact mass tests"] += 1
    print("PASS  finite blocks")
    for k, v in counts.items():
        print(k, v)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    constants()
    test()
