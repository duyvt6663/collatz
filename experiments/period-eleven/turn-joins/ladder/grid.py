"""Exact finite controls for grid.md. Run with Python 3, assertions enabled."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache


def step(x):
    return (3 * x + 1 if x & 1 else x) // 2


@lru_cache(None)
def at(x, duration):
    rank = 0
    for _ in range(duration):
        rank += x & 1
        x = step(x)
    return x, rank


def power2(i):
    return Q(2) ** i


def v2(x):
    return (x & -x).bit_length() - 1


def check_grid():
    limit = 255
    ages = {}
    d = {}
    for x in range(1, limit + 1):
        j = 0
        while at(x, j)[0] != 1:
            j += 1
            assert j <= 512
        ages[x] = j
        d[x] = j - 2 * at(x, j)[1]
    fixed_date = max(ages.values())
    rows = [at(x, fixed_date) for x in range(1, limit + 1)]
    clocks = [d[x] for x in range(1, limit + 1)]
    assert len(set(rows)) == len(set(clocks)) == len(set(zip(rows, clocks)))
    odd = range(1, limit + 1, 2)
    # Use unit scale p=1. alpha[x] below represents exp(alpha_x).
    alpha = {x: Q(x) / power2(d[x]) for x in odd}
    for a in (Q(1), Q(5, 4), Q(3, 2), Q(7, 4)):
        for i in range(8):
            u = int(a * 2**i)
            grid = defaultdict(set)
            for x in odd:
                q = i - d[x]
                while alpha[x] <= a * power2(q):
                    grid[q].add(x * 2**(i - q - d[x]))
                    q -= 1
            direct = defaultdict(set)
            for x in range(1, u + 1):
                direct[i - d[x]].add(x)
            assert grid == direct
            assert sum(len(g)**2 for g in grid.values()) == sum(
                n * n for n in Counter(rows[:u]).values())
    # Count by the least common padding and all its common doubles.
    jumps = Counter()
    energy = Q(0)
    for x in odd:
        for y in odd:
            m = max(x * 2**max(d[y] - d[x], 0),
                    y * 2**max(d[x] - d[y], 0))
            small, large = (x, y) if d[x] <= d[y] else (y, x)
            assert m == large * max(1, alpha[small] / alpha[large])
            energy += (min(alpha[x], alpha[y]) /
                       (x * y * max(alpha[x], alpha[y])))**2
            while m <= limit:
                jumps[m] += 1
                m *= 2
    direct = Counter()
    for x, row in enumerate(rows, 1):
        for y, other in enumerate(rows, 1):
            if row == other:
                direct[max(x, y)] += 1
    assert direct == jumps
    # Integrate F(t)^2 from each breakpoint log(alpha) to the next.
    weights = Counter()
    for x in odd:
        weights[alpha[x]] += power2(-2 * d[x])
    acc = Q(0)
    integral_times_four = Q(0)
    for a in sorted(weights):
        integral_times_four += ((acc + weights[a])**2 - acc**2) / a**4
        acc += weights[a]
    assert energy == integral_times_four
    print("grid", 32, "cutoffs,", sum(jumps.values()), "ordered pairs through",
          limit, "and exact finite energy at s=2")


def check_turns():
    p, v, j, m, entrance = 495, 639, 88, 5, 62
    z, a = at(p, j)
    assert z == 2 and at(v, j - m) == (z, a)
    assert at(p, entrance)[0] == z
    assert all(at(p, i)[0] > 2 for i in range(entrance))
    assert all(at(v, i)[0] > 2 for i in range(j - m))
    assert at(p, j - 1)[0] != at(v, j - m - 1)[0]
    b = v2(p + 1)
    e = b + 2
    horizon = max(entrance, e)
    checked = 0
    overlaps = 0
    for k in (1, 2, 3, 4, 6):
        # A nonprimitive grouping tests only sufficiency of common labels.
        period = 2 * k
        blocks = (j - horizon - 1) // period
        sites = []
        age = 0
        for n in range(blocks * k + 1):
            while not (at(v, age)[0] & 1):
                age += 1
            x, rank = at(v, age)
            assert rank == n and age < j - m
            block, i = divmod(n, k)
            shift = (3**i - 1).bit_length()
            lead = block * period + shift - age
            sites.append((x, block, i, lead, age))
            age += 1
        assert len({s[0] for s in sites}) == len(sites)
        for first in range(blocks + 1):
            date = j - first * period
            state, rank = at(p, date)
            scale = power2(date - m) * state / 3**rank
            active = [s for s in sites if s[1] >= first]
            for x, _, _, lead, _ in active:
                assert x <= power2(lead) * scale
            bottom = min(s[3] for s in active)
            top = max(s[3] for s in active) + 2
            for h_max in range(bottom, top + 1):
                u = int(power2(h_max) * scale)
                used = set()
                lower = 0
                for h in range(bottom, h_max + 1):
                    for i in range(k):
                        labels = set()
                        count = 0
                        for x, block, r, lead, age in active:
                            if r != i or lead > h:
                                continue
                            y = x * 2**(h - lead)
                            assert y <= u and y not in used
                            used.add(y)
                            count += 1
                            duration = h - lead + j - m - age + block * period
                            labels.add((duration, at(y, duration)))
                        assert len(labels) <= 1
                        lower += count**2
                # For the primitive period of one, test the disjoint opening too.
                if k == 1:
                    h = 0
                    while p * 2**h <= u:
                        count = 0
                        for ell in range(h + 1):
                            root = 2**ell * p + (2**(ell + ell % 2) - 1)//3
                            y = root * 2**(h - ell)
                            if y <= u:
                                assert y not in used
                                assert at(y, e+h) == at(p, e)
                                used.add(y)
                                count += 1
                        lower += count**2
                        if m + h <= h_max:
                            new = sum(lead <= m + h for x, block, i, lead, age in active)
                            lower += 2 * new * count
                            overlaps += 2 * new * count
                        h += 1
                direct = Counter(at(y, 512) for y in used)
                exact = sum(n * n for n in direct.values())
                assert exact >= lower and (k != 1 or exact == lower)
                checked += 1
    assert overlaps > 0
    print("turn construction", checked, "simultaneous cutoffs across five groupings,",
          overlaps, "cross terms over all tests")


def check_constants():
    # Rational upper bounds for sqrt(2), 1-2^(-3/2), and log(2).
    root = Q(141421357, 10**8)
    assert root**2 > 2
    assert Q(9, 8) / (1 - root/2)**2 < Q(13114, 1000)
    log_two = 2 * sum(Q(1, (2*i + 1) * 3**(2*i + 1)) for i in range(12))
    log_two += Q(2, 25 * 3**25) * Q(9, 8)
    assert 3 * (1 - 1/(2*root))**2 * log_two < Q(869, 1000)
    print("constants", "13.114 and .869")


if __name__ == "__main__":
    check_grid()
    check_turns()
    check_constants()
