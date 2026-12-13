#!/usr/bin/env python3
"""Show why the map/step convention has to be fixed before quoting 3,870.

This is a small supplementary check to check_descend.py.  It counts descent
among representatives n = 2^12 + r for two standard readings of "12 steps":

  shortcut (Terras) map T1, 12 iterations
  standard Collatz map T,  12 ordinary iterations

The second number is also present in experiments/pilot-sat-4/RESULT.md
(k=12 row: 3,680 ordinary-step certificates out of 4,096), so the count is
convention-dependent even though both finite computations are correct.
"""
from __future__ import annotations

K = 12
MOD = 1 << K


def shortcut(n: int) -> int:
    return (3 * n + 1) // 2 if n & 1 else n // 2


def ordinary(n: int) -> int:
    return 3 * n + 1 if n & 1 else n // 2


def count_descend(f, k: int) -> int:
    total = 0
    for r in range(MOD):
        n0 = MOD + r
        x = n0
        for _ in range(k):
            x = f(x)
            if x < n0:
                total += 1
                break
    return total


if __name__ == "__main__":
    shortcut_count = count_descend(shortcut, K)
    ordinary_count = count_descend(ordinary, K)
    print(f"shortcut/Terras T1, {K} iterations, reps 4096..8191: {shortcut_count}")
    print(f"standard Collatz T, {K} ordinary steps, reps 4096..8191: {ordinary_count}")
    print("difference shortcut - ordinary:", shortcut_count - ordinary_count)
    print("pilot-sat-4 k=12 ordinary-step certificates: 3680 "
          "(experiments/pilot-sat-4/RESULT.md line 101)")
