"""Replay the two reference counts and actual signed words at finite deadlines."""
from collections import Counter
from functools import lru_cache


def step(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def reference(x):
    while x > 65536:
        y = x
        odds = 0
        for i in range(1, x.bit_length()):
            odds += y % 2
            if 10000*odds <= 6309*i:
                break
            y = step(y)
        else:
            return 0
        x = step(x)
    return int(x == 65536)


@lru_cache(None)
def deadline(x, t):
    if x <= 2 or not t:
        return int(x > 2)
    return deadline(step(x), t-1)


def counts(K):
    length, s = 2**(K-K//2), 5*K
    rows = []
    for left in range(2**K, 2**(K+1), length):
        right = left + length
        a_count = sum(reference(a) for a in range(left, right))
        h_count = sum(reference(3*a+2) for a in range(left, right))
        plus, minus, difference = 0, 0, 0
        for a in range(left + (5651-left) % 6561, right, 6561):
            x = 65536*((a-5651)//6561)+56444
            word = tuple(deadline(v, s+16) for v in (x, 9*x+8, 81*x+80))
            plus += word == (0, 1, 0)
            minus += word == (1, 0, 1)
            difference += deadline(a, s)-deadline(3*a+2, s)
        assert plus-minus == difference
        rows.append((a_count, h_count, 6561*difference))
    return rows


def in_rectangle(a, h, K):
    length = 2**(K-K//2)
    return (49*length < 100*a < 51*length and a > h
            and length**2 < 10000*K*(a-h)**2 < 4*length**2)


def check(rows, K):
    histogram = Counter()
    for a, h, b in rows:
        histogram[a, h] += b
    for m in {-1} | {a for a, _, _ in rows}:
        for n in {-1} | {h for _, h, _ in rows}:
            assert sum(b for a, h, b in rows if a <= m and h <= n) == sum(
                b for (a, h), b in histogram.items() if a <= m and h <= n)
    ordered = sum(b for a, h, b in rows if a > h)
    # Count each strict ordering once via disjoint slices H = j < A.
    assert ordered == sum(sum(b for (a, h), b in histogram.items()
                              if h == j and a > j)
                          for j in {h for _, h, _ in rows})
    assert sum(b for a, h, b in rows if in_rectangle(a, h, K)) == sum(
        b for (a, h), b in histogram.items() if in_rectangle(a, h, K))
    return {(a > h)-(a < h) for a, h, _ in rows}


if __name__ == "__main__":
    # Synthetic boundaries avoid assuming rare events in the small tables.
    K = 64
    length = 2**32
    a = length//2
    assert in_rectangle(a, a-length//512, K)
    assert not in_rectangle(a, a+length//512, K)
    assert not in_rectangle(a, a-length//256, K)
    assert not in_rectangle(a, a-length//1024, K)
    cases, directions = 0, set()
    for K in range(14, 19):
        sample = counts(K)
        directions.update(check(sample, K))
        cases += len(sample)
    assert directions == {-1, 0, 1}
    print(f"Verified {cases} blocks with both orderings, ties and all threshold pairs.")
