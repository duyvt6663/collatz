"""Finite checks of the outcome partition and the relative-count algebra.

No limiting estimate is tested. The mirror rule supplies an actual other cycle.
"""
from fractions import Fraction
from itertools import product


def path(start, sign, horizon):
    row = [start]
    for _ in range(horizon):
        x = row[-1]
        row.append((3*x+sign)//2 if x % 2 else x//2)
    return row


def classify(row):
    if min(row) <= 2:
        return (False, False, False)
    repeated = len(set(row)) < len(row)
    return (True, repeated, not repeated)


def check_paths():
    cases = 0
    flags = set()
    for sign in (1, -1):
        for k in range(2, 12):
            for x in range(2**k, 2**(k+1)):
                row = path(x, sign, 5*k)
                fail, cycle, escape = classify(row)
                flags.add((sign, fail, cycle, escape))
                assert int(fail) == int(cycle) + int(escape)
                if cycle:
                    extension = path(x, sign, 15*k)
                    assert min(extension) > 2
                    assert set(extension) == set(row)
                cases += 1
    assert (-1, True, True, False) in flags
    assert (1, True, False, True) in flags
    assert (1, False, False, False) in flags
    return cases


def check_counts():
    # Arbitrary reference and proxy bits. 0=successful, 1=cycle, 2=escape.
    cases = 0
    for row in product(range(6), repeat=5):
        a = sum(x % 2 for x in row)
        rest = [x//2 for x in row if x % 2 == 0]
        r_any = sum(x == 0 for x in rest)
        r_cycle = sum(x != 1 for x in rest)
        r_escape = sum(x != 2 for x in rest)
        assert r_any <= min(r_cycle, r_escape)
        assert r_cycle + r_escape == len(row) - a + r_any
        cases += 1
    return cases


def check_grid():
    # Grid spacing h. Driver maxima in units h/4. Exhaust extremal
    # choices on a line of grid points and test the corridor charge.
    for m in range(1, 257):
        reach = Fraction(m, 4)
        assert 4 + 2*reach <= 72*reach**2
        assert 72*reach**2 <= 100*reach**2
        positions = sum(abs(j) <= reach + Fraction(1, 4)
                        for j in range(-70, 71))
        assert positions <= 3 + 2*reach


if __name__ == "__main__":
    check_grid()
    print("Outcome partition on", check_paths(), "paths and",
          check_counts(), "synthetic blocks. Grid constants verified.")
