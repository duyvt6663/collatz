#!/usr/bin/env python3
"""Check the four n whose 10.46*ln(n) is closest to an integer.

The production script uses IEEE-754 double logarithms.  For integer step
counts, `steps <= floor(10.46*ln n)` is equivalent to `steps <= 10.46*ln n`.
We recompute the four nearest-to-integer thresholds with 80-digit Decimal
arithmetic and check that the integer floor agrees.
"""
from decimal import Decimal, getcontext

getcontext().prec = 80
NEAREST = [10394504, 15236386, 63925657, 85159646]


def ordinary_steps(n: int) -> int:
    steps = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        steps += 1
    return steps


def main() -> int:
    for n in NEAREST:
        x = Decimal("10.46") * Decimal(n).ln()
        floor = int(x)
        steps = ordinary_steps(n)
        print(f"n={n} steps={steps} threshold={x} floor={floor} "
              f"within_by_real={steps <= x} within_by_floor={steps <= floor}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
