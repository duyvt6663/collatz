"""Exact counts from lists of first arrivals. No high lifts are sampled here."""

from bisect import bisect_right
from itertools import product


def totals(rows, date):
    """Each row contains a half count and sorted full d dates, with repeats."""
    upper = lower = retained = half = 0
    for b, dates in rows:
        f = bisect_right(dates, date)
        upper += max(f - 839 * b, 0)
        lower += max(838 * b - f, 0)
        retained += f - min(b, max(f - 838 * b, 0))
        half += b
    assert upper - lower == retained - 838 * half
    return upper, lower


def first_lead(rows):
    """Date of the first strict lead, or None if no such arrival exists."""
    half = 0
    kept = []
    for b, dates in rows:
        if b < 0 or any(x > y for x, y in zip(dates, dates[1:])):
            raise ValueError("Need nonnegative counts and sorted hit times")
        half += b
        kept.extend(dates[: 838 * b])
        kept.extend(dates[839 * b :])
    target = 838 * half
    return sorted(kept)[target] if len(kept) > target else None


def check():
    # Abstract count inputs exercise ties, missing ranks, zero half counts,
    # incomplete middle intervals, and simultaneous arrivals in different rows.
    choices = []
    for b in range(4):
        for delta in range(-2, 4):
            for start in (838 * b, 839 * b):
                f = max(0, start + delta)
                choices.append((b, [1 + i // 333 for i in range(f)]))
    tested = 0
    for rows in product(choices, repeat=2):
        expected = None
        before = (0, 838 * sum(b for b, _ in rows))
        for d in range(10):
            u, low = totals(rows, d)
            gain = (u - low) - (before[0] - before[1])
            assert 0 <= gain <= sum(ds.count(d) for _, ds in rows)
            before = u, low
            if u > low and expected is None:
                expected = d
            assert (u > low) == (expected is not None)
        assert first_lead(rows) == expected
        tested += 1
    print(f"First lead and increment tests passed on {tested} abstract tables")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
