"""Exact finite checks for Critical-row.md. No third-party dependencies."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod


def ln_bounds(z):
    """Rational bounds via the atanh series using a geometric remainder."""
    z = F(z)
    assert z >= 1
    t = (z - 1) / (z + 1)
    n = 40
    lo = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(n))
    return lo, lo + 2 * t ** (2 * n + 1) / ((2 * n + 1) * (1 - t * t))


def check_constants():
    two, two_hi = ln_bounds(2)
    three, three_hi = ln_bounds(3)
    a, a_hi = three / two_hi, three_hi / two
    assert F("1.5849") < a < a_hi < F("1.5850")

    def bracket_root(x):
        l1, u1 = ln_bounds(1 / x)
        l2, u2 = ln_bounds(1 / (1 - x))
        return x * (l1 - three_hi) + (1 - x) * l2, x * (u1 - three) + (1 - x) * u2

    q, q_hi = F("0.609089767923818"), F("0.609089767923819")
    assert bracket_root(q)[0] > 0 > bracket_root(q_hi)[1]
    tau = ln_bounds(q / (1 - q))[0] / two_hi
    tau_hi = ln_bounds(q_hi / (1 - q_hi))[1] / two
    assert 0 < tau < tau_hi < F("0.640")
    d, d_hi = 1 - a_hi * q_hi, 1 - a * q
    p, p_hi = a / (a + d_hi), a_hi / (a_hi + d)
    r, r_hi = 3 * a / (2 * (a + tau_hi)), 3 * a_hi / (2 * (a_hi + tau))
    assert 1 < p * r < r
    assert 1 - d < p < p_hi < 1
    for name, low, high, digits in (
        ("q", q, q_hi, "0.6090897679"),
        ("d", d, d_hi, "0.0346155582"),
        ("p", p, p_hi, "0.9786268046"),
        ("gamma", 1 - p_hi, 1 - p, "0.0213731953"),
        ("r", r, r_hi, "1.0686196961"),
        ("eta", p * r, p_hi * r_hi, "1.0457798786"),
    ):
        assert F(digits) < low < high < F(digits) + F(1, 10**10)
        print(f"{name} = {digits}...")


def offsets(n, k):
    return [
        sum(2**i * 3 ** (k - j - 1) for j, i in enumerate(bits))
        for bits in combinations(range(n), k)
    ]


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def inverse(y, n):
    """Return odd count, least maximizing start and tie count."""
    if n == 0:
        return 0, y, 1
    k, x, a = inverse(2 * y, n - 1)
    if y % 3 != 2:
        return k, x, a
    k2, x2, a2 = inverse((2 * y - 1) // 3, n - 1)
    if k2 + 1 == k:
        return k, min(x, x2), a + a2
    if k2 + 1 > k:
        return k2 + 1, x2, a2
    return k, x, a


def forward(n):
    """Independent complete forward row, including every losing preimage."""
    result = {}
    for x in range(1, 6**n + 1):
        y, k = x, 0
        for _ in range(n):
            k += y % 2
            y = step(y)
        if y <= 3**n:
            if y not in result or k > result[y][0]:
                result[y] = k, x, 1
            elif k == result[y][0]:
                result[y] = k, result[y][1], result[y][2] + 1
            assert 3**k * x <= y * 2**n <= 3**k * x + 3**n - 2**n
    return result


def check_rows():
    wins = defaultdict(list)
    cells = ties = events = 0
    for n in range(10):
        period = 3**n
        row = {y: inverse(y, n) for y in range(1, period + 1)}
        if n <= 6:
            assert row == forward(n)
        for k in range(n + 1):
            modulus = 3**k
            inv = pow(2**n, -1, modulus)
            residues = {f * inv % modulus for f in offsets(n, k)}
            assert len(residues) <= min(comb(n, k), modulus)
            admitted = {y for y in row if row[y][0] >= k}
            assert admitted == {y for y in row if y % modulus in residues}
            assert len(admitted) == len(residues) * 3 ** (n - k)
            if k < n:
                assert sum(y > 2 * 3 ** (n - 1) for y in admitted) * 3 == len(admitted)
            events += 1
        for y, (k, x, multiplicity) in row.items():
            cells += 1
            ties += multiplicity > 1
            wins[x].append((n, F(3**k, 2**n * y)))

    for x, dates in wins.items():
        assert dates[0][1] <= F(1, x)
        for (i, score), (j, later) in zip(dates, dates[1:]):
            assert j == i + 1 and later <= score
        # Every winner was canonical at all earlier dates, even outside the box.
        n = dates[-1][0]
        y = x
        for j in range(n + 1):
            assert inverse(y, j)[1] == x
            y = step(y)
    print(f"{events} threshold sets, {cells} destinations, {ties} tied maxima")
    print(f"{len(wins)} distinct starters through date 9, no return after loss")


def check_blocks():
    """Compare increments of digit entropy by exact integer products."""
    total = comparisons = 0
    for b, k, m in [(4, 1, 7), (3, 1, 8), (4, 2, 5), (5, 3, 4), (6, 3, 3), (5, 2, 4)]:
        single = offsets(b, k)
        fs = [0]
        for j in range(m):
            fs = [3**k * old + 2 ** (b * j) * f for f in single for old in fs]
        count = comb(b, k) ** m
        assert len(fs) == len(set(fs)) == count
        assert max(fs) < 2 ** (m * b) * 3 ** (m * k)
        assert len({f % (3 ** (m * (k + b + 1))) for f in fs}) == count
        # Multiplication by the denominator 2^(m*b) permutes every digit prefix.
        # If C_i is the product below, b_i = log_3(C_i/C_(i+1))/count.
        products = []
        for i in range(m * k + 1):
            freq = Counter(f % 3**i for f in fs)
            products.append(prod(v**v for v in freq.values()))
        for i in range((m - 1) * k):
            assert (
                products[i + k] * products[i + 1] >= products[i] * products[i + k + 1]
            )
            comparisons += 1
        assert len(freq) < count  # genuine collisions at the natural precision
        print(f"B={b}, K={k}, m={m}, {count} words, {len(freq)} residues")
        total += count
    print(f"{total} block concatenations, {comparisons} entropy increment comparisons")


if __name__ == "__main__":
    check_constants()
    check_rows()
    check_blocks()
