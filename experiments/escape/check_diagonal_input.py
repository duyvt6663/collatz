"""Exact finite tests of the construction in Diagonal-input.md.

The tests enumerate finite analogues of the two residue conditions directly.
They do not test the asymptotic lower count or the late-winner bound.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def residue_data(word):
    """Return the number of odd inputs, start residue and destination residue."""
    k = offset = 0
    for i, letter in enumerate(word):
        if letter:
            k += 1
            offset = 3 * offset + (1 << i)
    length = len(word)
    start = (-offset * pow(3**k, -1, 1 << length)) % (1 << length)
    end = (offset * pow(2**length, -1, 3**k)) % 3**k
    return k, start, end


def short_lists(n):
    """Enumerate every forward gap list of length through n."""
    shortest = {}
    fast = set()
    for length in range(1, n + 1):
        for bits in range(1, 1 << length, 2):
            word = tuple((bits >> i) & 1 for i in range(length))
            r, _, residue = residue_data(word)
            shortest.setdefault((r, residue), word)
            if 3**r > 1 << length:
                fast.add((r, residue))
    return shortest, fast


@lru_cache(None)
def inverse(y, j):
    """Unrestricted maximum of 3^k at duration j by direct odd/even inversion."""
    if j == 0:
        return 1
    best = inverse(2 * y, j - 1)
    if y % 3 == 2:
        best = max(best, 3 * inverse((2 * y - 1) // 3, j - 1))
    return best


def histories(n, extra, horizon, cap):
    """Enumerate strict ascents, tracking slope competition separately."""
    paths = defaultdict(list)
    least = {}
    late = {}
    for x in range(1, cap + 1):
        y = x
        power = 1
        fast = True
        for j in range(1, horizon + n + extra + 1):
            if y & 1:
                power *= 3
            y = step(y)
            if y <= x:
                break
            least.setdefault(y, (x, j, power))
            if j > n + extra:
                late.setdefault(y, x)
            fast = fast and power > 1 << j
            if fast:
                paths[y].append((j, power, x))
    return paths, least, late


def project(n, extra, horizon, cap, y, original, records, protected, tally):
    """Check the ordinary minimum, slope optimum and their common projection."""
    paths, least, late = records
    total = horizon + n + extra
    if late.get(y, cap + 1) <= cap:
        tally["late ascending path"] += 1
        return None

    x, j, power = least[y]
    # y is larger than the witness start. A minimal start through the
    # horizon must ascend strictly up to its first arrival at y.
    assert x < y and x <= cap and n <= j <= n + extra
    assert y << j <= power * (x + j)
    candidates = paths[y]
    value = max(p << (total - t) for t, p, _ in candidates)
    winners = [(t, a) for t, p, a in candidates if p << (total - t) == value]
    assert len({t for t, _ in winners}) == 1
    m, w = min(winners)
    assert n <= m <= n + extra and x <= w <= cap
    assert value >= original << (total - n)
    assert value << (n + extra) <= original * 3**extra << total

    # For B=4 the least ratio larger than one is 9/8.
    assert extra == 4
    if (y << total) <= 8 * (n + extra) * value:
        tally["gap estimate too coarse"] += 1
        return None
    assert (j, x) == (m, w)
    assert power << (total - j) == value
    assert 32 * 3**extra * 2 * x > cap << extra

    z = x
    prefix = 1
    states = {z}
    for _ in range(n):
        if z & 1:
            prefix *= 3
        z = step(z)
        assert z not in states
        states.add(z)
    for state in states:
        assert protected.setdefault(state, x) == x

    assert prefix > 1 << n
    assert z * (1 << n) * value <= y * (1 << total) * prefix
    assert z * (1 << n) <= cap * prefix
    assert z <= y << extra
    for t, p, a in paths[z]:
        if t <= horizon:
            assert p << n < prefix << t or (t == n and p == prefix and a >= x)
    tally["projected"] += 1
    tally["projected from longer duration"] += int(j > n)
    return j, z


def verify(n, extra, tally):
    horizon = 2 * n
    largest = 9 * (1 << (n - 2))
    records = histories(n, extra, horizon, largest)
    shortest, fast = short_lists(n)
    by_count = defaultdict(set)
    projected = defaultdict(set)
    protected = {}

    for (r, residue), suffix in shortest.items():
        # When 3^r < 2^n, every fast rival using ≤ r gaps is shorter than n.
        if 3**r >= 1 << n:
            continue
        if any((i, residue % 3**i) in fast for i in range(1, r + 1)):
            continue
        word = (1,) * (n - len(suffix)) + suffix
        k, start, _ = residue_data(word)
        power = 3**k
        if 2 * power <= 3 << n:
            continue
        tally["selected residue lists"] += 1
        for x in range(start, largest + 1, 1 << n):
            y = x
            pref = 1
            for j, bit in enumerate(word, start=1):
                assert y % 2 == bit
                if bit:
                    pref *= 3
                assert pref > 1 << j
                y = step(y)
            assert y % 3**r == residue
            assert 3 * x * power <= 3 * y * (1 << n) <= (3 * x + n) * power
            assert y not in by_count[r]
            by_count[r].add(y)
            for s in range(n):
                assert 3 * inverse(y, s) << n <= 2 * power << s
                tally["unrestricted shorter comparisons"] += 1
            for cap in (1 << n, 5 * (1 << (n - 2)), largest):
                if 3 * x + n > 3 * cap or x <= 2 * n or 32 * x <= cap:
                    continue
                tally["witness cases"] += 1
                case = project(
                    n, extra, horizon, cap, y, power, records, protected, tally
                )
                if case is not None:
                    j, z = case
                    group = projected[r, j, cap]
                    assert z not in group
                    group.add(z)
                    tally["binary-cutoff projections"] += int(cap == 1 << n)
    # Independent unpruned replay of every possible smaller start.
    upper = max(protected.values(), default=1)
    for v in range(1, upper):
        state = v
        for _ in range(horizon + 1):
            assert protected.get(state, 0) <= v
            state = step(state)
    tally["ordinary rival states"] += (upper - 1) * (horizon + 1)
    tally["distinct clear starts by date"] += len(set(protected.values()))
    inverse.cache_clear()


if __name__ == "__main__":
    # For |b|≤4 and |a|≥4, 3^a 2^b lies outside [1,2].
    ratios = [
        Fraction(3) ** a * Fraction(2) ** b for a in range(-3, 4) for b in range(-4, 5)
    ]
    assert min(v for v in ratios if v > 1) == Fraction(9, 8)
    results = Counter()
    for n in range(4, 18):
        verify(n, 4, results)
    for label, count in sorted(results.items()):
        print(label, count)
    assert results["projected from longer duration"] > 0
    assert results["late ascending path"] > 0
    assert results["binary-cutoff projections"] > 0
