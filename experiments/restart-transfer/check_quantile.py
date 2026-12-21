"""Exact arithmetic checks for Quantile.md. No trajectory sieve is run here."""

from fractions import Fraction as F
from itertools import product


def lower_histogram(grid, terms):
    """Frequencies after each update v -> grid*c + floor(2v/3), c=0..4."""
    counts = [1]
    for _ in range(terms):
        counts.extend([0] * (-len(counts) % 3))
        # Triples (3k, 3k+1, 3k+2) map to (2k, 2k, 2k+1).
        reduced = [0] * (len(counts) // 3 * 2)
        reduced[::2] = [a + b for a, b in zip(counts[::3], counts[1::3])]
        reduced[1::2] = counts[2::3]
        padded = [0] * (4 * grid) + reduced + [0] * (4 * grid)
        counts = [
            padded[i] + padded[i-grid] + padded[i-2*grid]
            + padded[i-3*grid] + padded[i-4*grid]
            for i in range(4 * grid, len(padded))
        ]
    assert sum(counts) == 5**terms
    return counts


def quantile():
    # Independent checks of the rounded recurrence, including overlapping shifts.
    for grid in (1, 3, 10):
        table = lower_histogram(grid, 6)
        brute = [0] * len(table)
        for digits in product(range(5), repeat=6):
            value = 0
            for digit in digits:
                value = grid * digit + 2 * value // 3
            brute[value] += 1
        assert table == brute

    grid = 50_000
    terms = 40
    table = lower_histogram(grid, terms)
    index = 215_152
    below = sum(table[:index])
    through = below + table[index]
    assert 5 * below < 5**terms < 5 * through
    q = F(index, grid)
    assert q == F("4.30304")
    assert F(index + 2, grid) + 12 * F(2, 3)**terms < F("4.303082")
    assert 6 * F(8, 9) * (1 - F(2, 3)**terms) > 5
    print("40 digits: counts below and through 215152:", below, through)
    print("4.30304 <= all-A lower fifth < 4.303082")
    return q


def terminal_spans():
    results = []
    for rows in product("AB", repeat=5):
        u = [9**5]
        for row in rows:
            assert u[-1] % 9 == 0
            u.append(u[-1] // 9 * (6 if row == "A" else 8))
        sums = [0]
        for weight in u:
            sums = [a + c * weight for c in range(5) for a in sums]
        sums.sort()
        count = 3 * 5**5
        span = min(b - a for a, b in zip(sums, sums[count-1:]))
        total = sum(u[:5]) + 9 * u[5]
        results.append((2 * span - total, span, total, "".join(rows)))
    assert min(results) == (15683, 273562, 531441, "BBBBB")
    assert 15683 * 204 > 54 * 9**5
    assert 3 * F(9, 8)**39 > 204
    assert F(3, 2)**9 > 36
    print("32 terminal words: minimum (2*span-total, span, total, rows)", min(results))


def cap_from_range(q, bits):
    # Conditional transfer only. The caller supplies a separately verified range.
    Y = 3 * 2**bits
    y_plus = 9 * (Y // 9 + 1)
    cap = (8 * q * (y_plus - 1)) // 9
    assert cap < 5 * Y
    print(f"If y = 3,6,...,3*2^{bits} are covered, the cap is {cap}.")


if __name__ == "__main__":
    terminal_spans()
    q = quantile()
    for bits in (70, 74, 76):
        cap_from_range(q, bits)
