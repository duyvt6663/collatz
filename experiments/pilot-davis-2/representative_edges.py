#!/usr/bin/env python3
"""Show the small-representative trap for the shortcut test.

For the shortcut map and K=12, testing literal n in 0..4095 gives 3,868, not
3,870, because the small representatives 0 and 1 never fall below themselves.
For n >= 2 in any class, the parity-prefix drop criterion is independent of
the representative, so the class count is the 4,096..8,191 count of 3,870.
"""
from __future__ import annotations

K = 12
MOD = 1 << K


def T(n: int) -> int:
    return (3 * n + 1) // 2 if n & 1 else n // 2


def count_range(lo: int, hi: int) -> tuple[int, list[int]]:
    total = 0
    first_survivors: list[int] = []
    for n in range(lo, hi + 1):
        x = n
        drop = False
        for _ in range(K):
            x = T(x)
            if x < n:
                drop = True
                break
        if drop:
            total += 1
        elif len(first_survivors) < 10:
            first_survivors.append(n)
    return total, first_survivors


if __name__ == "__main__":
    for lo, hi, label in [
        (0, MOD - 1, "0..4095"),
        (1, MOD, "1..4096"),
        (MOD, 2 * MOD - 1, "4096..8191"),
    ]:
        total, first = count_range(lo, hi)
        print(
            f"{label}: descend={total} survivors={hi - lo + 1 - total} "
            f"first_survivors={first}"
        )
