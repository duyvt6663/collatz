"""Finite checks for paths of exact joins at an unchanged deadline."""
from itertools import product


def segments(word, cycle, direction):
    # Read in either direction from every late leader.
    n = len(word)
    occupied = set()
    incomplete = 0
    long = 0
    cap = 3
    for start in range(n):
        if word[start] != (1, 0):
            continue
        for distance in range(n+1):
            j = start + direction*distance
            if not cycle and not 0 <= j < n:
                incomplete += 1
                break
            j %= n
            assert j not in occupied
            occupied.add(j)
            if word[j] == (0, 1):
                long += int(distance > cap)
                break
            if distance:
                expected = int(direction < 0)
                assert word[j] == (expected, expected)
        else:
            raise AssertionError("late leader on a cycle without a reverse")
    assert incomplete <= int(not cycle)
    assert long * cap <= n
    return incomplete, long


def all_paths():
    bits = tuple(product((0, 1), repeat=2))
    counts = [0, 0]
    exact = 0
    for n in range(1, 9):
        for word in product(bits, repeat=n):
            if any(a[1] < b[0] for a, b in zip(word, word[1:])):
                continue
            for cycle in (False, True):
                if cycle and word[-1][1] < word[0][0]:
                    continue
                counts[int(cycle)] += 1
                pairs = zip(word, word[1:]+word[:int(cycle)])
                exact += all(a[1] == b[0] for a, b in pairs)
                for direction in (-1, 1):
                    segments(word, cycle, direction)
    # All interior transitions have three choices, or two for equal labels.
    assert counts == [sum(4*3**(n-1) for n in range(1, 9)),
                      sum(3**n for n in range(1, 9))]
    assert exact == sum(2**(n+1)+2**n for n in range(1, 9))
    print("Open paths, cycles, equal joins", *counts, exact)


def clocks():
    strict = 0
    for elapsed, extra, lag, deadline in product(range(12), range(11), range(1, 8), range(24)):
        # Same continuation after the two first entries.
        a = elapsed + extra
        b = elapsed + lag + extra
        assert (b > deadline) >= (a > deadline)
        strict += (b > deadline) != (a > deadline)
    assert strict > 0
    print("Strict finite comparisons", strict)


if __name__ == "__main__":
    assert __debug__
    all_paths()
    clocks()
