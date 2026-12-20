"""Exact finite tests for Terminal-alignment.md. Python 3.9+, standard library only."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache


def T(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


@lru_cache(None)
def f(y, t):
    if not t:
        return F(1)
    score = f(2 * y, t - 1)
    if y % 3 == 2:
        score = max(score, 3 * f((2 * y - 1) // 3, t - 1))
    return score / 2


def row(t, retained):
    return {
        y: f(y, t) / y
        for y in range(1, 3**t + 1)
        if not retained or all(f(y, t) > f(y, j) for j in range(2 * t + 1) if j != t)
    }


def advance(scores):
    output = defaultdict(F)
    for x, weight in scores.items():
        y = T(x)
        output[y] = max(output[y], weight)
    return output


def check(retained, N):
    rows = {t: row(t, retained) for t in range(1, N + 1)}
    excess = {}
    count = 0
    for t in range(1, N):
        propagated = advance(rows[t])
        excess[t] = sum(max(0, w - propagated[y]) for y, w in rows[t + 1].items())
        outside = sum(f(y, t) / y for y in range(3**t + 1, 6 * 3**t + 1))
        a = sum(f(y, t) for y in range(1, 3**t + 1)) / 3**t
        assert 0 <= excess[t] <= outside <= 5 * a
        assert a**36 * 2**t <= 2**36

    for L in range(1, N + 1):
        bound = sum(rows[L].values())
        envelope = rows[L]
        for t in range(L, N + 1):
            if t > L:
                moved = advance(envelope)
                for y, w in rows[t].items():
                    moved[y] = max(moved[y], w)
                envelope = {y: v for y, v in moved.items() if v}
                bound += excess[t - 1]
            full, masked = defaultdict(F), defaultdict(F)
            for i in range(L, t + 1):
                for y, value in rows[i].items():
                    Y = y
                    for _ in range(t - i):
                        Y = T(Y)
                    full[Y] = max(full[Y], value)
                    if y > i and (y + i) % 3:
                        masked[Y] = max(masked[Y], value)
            assert full == envelope
            assert sum(masked.values()) <= sum(full.values()) <= bound
            count += 1
    print("PASS windows", count, "excess bounds", N - 1, "retained", retained)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    check(False, 7)
    f.cache_clear()
    check(True, 6)
