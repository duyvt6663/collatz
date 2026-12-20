"""Finite checks for Filtered-row.md. The large-n input is a written argument."""

from fractions import Fraction as Q
from functools import lru_cache


def step(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def projected(x, n):
    power = 1
    for _ in range(n):
        if x & 1:
            power *= 3
        x = step(x)
    return x, Q(power, 1 << n)


def histories(U, cutoff):
    """All positive-prefix paths from the start pool, including equal scores."""
    paths = {}
    for x in range(1, U + 1):
        power = 1
        y = x
        for t in range(1, cutoff + 1):
            if y & 1:
                power *= 3
            y = step(y)
            if power <= 1 << t:
                break
            paths.setdefault(y, []).append((t, Q(power, 1 << t), x))
    return paths


@lru_cache(None)
def inverse_power(y, t):
    """Direct all-start inverse comparison, with no prefix restriction."""
    if not t:
        return 1
    p = inverse_power(2 * y, t - 1)
    if y % 3 == 2:
        p = max(p, 3 * inverse_power((2 * y - 1) // 3, t - 1))
    return p


def earlier_and_best(U, cutoff, paths):
    checked = 0
    for y in range(1, U + 1):
        a = [(0, Q(1), y)] + paths.get(y, [])
        b = [(t, Q(inverse_power(y, t), 1 << t)) for t in range(cutoff + 1)]
        assert max(v for t, v, x in a) == max(v for t, v in b)
        assert min((t for t, v, x in a if v > 1), default=None) == min(
            (t for t, v in b if v > 1), default=None
        )
        checked += len(b)
    inverse_power.cache_clear()
    return checked


def verify(U, N, max_B, use_inverse=False):
    cutoff = 2 * (N + max_B)
    paths = histories(U, cutoff)
    count = nontrivial = ties = discarded = 0
    if use_inverse:
        print("Inverse cells checked", earlier_and_best(U, cutoff, paths))
    for B in range(1, max_B + 1):
        for n in range(1, N + 1):
            Y = U << B
            by_duration = {}
            for y in range(U // 2 + 1, U + 1):
                pool = [(t, v, x) for t, v, x in paths.get(y, []) if t <= 2 * (n + B)]
                if not pool or min(t for t, v, x in pool) < n:
                    continue
                peak = max(v for t, v, x in pool)
                winners = [(t, x) for t, v, x in pool if v == peak]
                assert len(set(t for t, x in winners)) == 1
                m, x = winners[0]
                if m > n + B:
                    discarded += 1
                    continue
                z, prefix = projected(x, n)
                assert n <= m and 1 < peak <= Q(3, 2) ** (B + 1)
                assert 0 < z <= Y
                assert Q(Y, 3 * 4**B) < z / prefix <= y / peak < y
                for t, v, a in paths.get(z, []):
                    if t <= 2 * n:
                        assert v < prefix or (t == n and v == prefix)
                if use_inverse:
                    for t in range(2 * n + 1):
                        rival = Q(inverse_power(z, t), 1 << t)
                        assert rival == prefix if t == n else rival < prefix
                group = by_duration.setdefault(m, set())
                assert z not in group
                group.add(z)
                count += 1
                nontrivial += int(m > n)
                ties += int(len(winners) > 1)
    print(
        "Pool",
        U,
        "projections",
        count,
        "earlier date",
        nontrivial,
        "ties",
        ties,
        "discarded long dates",
        discarded,
    )
    assert nontrivial > 0 and discarded > 0


def log_bounds(x):
    # Enclose ln(x) by the odd-power series and a geometric remainder.
    t = (x - 1) / (x + 1)
    assert 0 <= t < 1
    v = 2 * sum(t**i / i for i in range(1, 100, 2))
    return v, v + 2 * t**101 / (101 * (1 - t * t))


def entropy_bounds(q):
    a, b = log_bounds(1 / q)
    c, d = log_bounds(1 / (1 - q))
    u, v = log_bounds(Q(2))
    return (q * a + (1 - q) * c) / v, (q * b + (1 - q) * d) / u


def exponent_check():
    l2, u2 = log_bounds(Q(2))
    l3, u3 = log_bounds(Q(3))
    q0 = Q(630929753571457, 10**15)
    q1 = Q(630929753571458, 10**15)
    assert Q(1, 2) < q0 < l2 / u3 <= u2 / l3 < q1 < 1
    # Binary entropy decreases on this interval.
    d0 = 1 - entropy_bounds(q0)[1]
    d1 = 1 - entropy_bounds(q1)[0]
    assert 21 * d0 > 1
    assert Q(968425453101, 10**12) < 1 - d1 * q1 < 1 - d0 * q0 < Q(968425453102, 10**12)
    print("21 delta > 1 and 0.968425453101 < p* < 0.968425453102")


if __name__ == "__main__":
    exponent_check()
    verify(256, 6, 3, True)
    verify(1 << 15, 24, 8)
