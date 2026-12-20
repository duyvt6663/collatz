"""Exact slope thresholds and first-arrival comparison checks for Calibration.lean."""

from fractions import Fraction as Q


def cutoffs(n):
    """Running minimum of (larger-smaller)/smaller for neighboring powers."""
    gap, j, power = Q(1), 0, 1
    for d in range(1, n + 1):
        two = 1 << d
        while 3 * power < two:
            power *= 3
            j += 1
        assert power < two < 3 * power
        gap = min(gap, Q(two - power, power), Q(3 * power - two, two))
        yield 1 + (2 * d * gap.denominator) // (3 * gap.numerator)


def exhaustive(n):
    """The original finite test with every triple of counts, without logarithms."""
    result = 1
    for m in range(2 * n + 1):
        for a in range(n + 1):
            u = 3**a << m
            for b in range(m + 1):
                v = 3**b << n
                if u != v:
                    result = max(result, 1 + (2 * n * min(u, v)) // abs(u - v) // 3)
    return result


def paths(bound, cap, ascending):
    rows = [[] for _ in range(cap + 1)]
    for x in range(1, bound + 1):
        z = x
        numerator = 1
        for j in range(cap + 1):
            # Common denominator 2^cap, with the least start first among ties.
            rows[j].append((z, x, numerator << (cap - j)))
            if z & 1:
                z = (3 * z + 1) // 2
                numerator *= 3
            else:
                z //= 2
            if ascending and z <= x:
                break
    return rows


def compare(bound, n_max, ascending):
    # A winner starting through B has corrected height at most B+n/3.
    # Include the possible competitors above B before restricting the output.
    rows = paths(bound + (n_max + 2) // 3, 2 * n_max, ascending)
    first, best = {}, {}
    results = []
    for j, row in enumerate(rows):
        for z, x, power in row:
            if z not in first or x < first[z][0]:
                first[z] = (x, j)
            if z not in best or (power, -x) > best[z][:2]:
                best[z] = (power, -x, j)
        if j % 2:
            continue
        n = j // 2
        ordinary = set()
        corrected = set()
        for z, x, power in rows[n]:
            if x > bound:
                continue
            if first[z] == (x, n):
                ordinary.add(x)
            if best[z] == (power, -x, n):
                corrected.add(x)
        results.append((ordinary, corrected))
    return results


if __name__ == "__main__":
    table = [0, *cutoffs(1024)]
    for n in [*range(1, 21), 71]:
        assert exhaustive(n) == table[n]
    assert table[71] == 4106
    for n in (10, 20, 32, 64, 71, 128, 256, 512, 1024):
        print(f"n = {n}, least B for the gap test = {table[n]}")
    assert compare(128, 40, False) == compare(128, 40, True)
    bound = 16384
    checks = 0
    differences = []
    for n, (ordinary, corrected) in enumerate(compare(bound, 71, True)):
        if n:
            checks += bound - table[n] + 1
        for x in sorted(ordinary ^ corrected):
            assert x < table[n]
            differences.append((x, n, x in ordinary, x in corrected))
    print("Verified comparisons above the date-specific thresholds:", checks)
    print("Disagreements below threshold (start, date, first, best):", len(differences))
    if differences:
        print("First and last in date order:", differences[0], differences[-1])
        print("Largest disagreeing start:", max(differences))
