"""Materialize and compare all pairs below 2^990 in memory only."""
from bisect import bisect_left

from seeds import G, POWERS, follow, rows


def lifted():
    # For each 6-block prefix, find all suffixes producing k < 2^486.
    inv = pow(3, -318, 2**505)
    right = sorted((x*inv % 2**505, word) for x, _, word in rows(G, 6, endpoint=True))
    for r, b, left in rows(G, 6):
        lo = b*inv % 2**505
        idx = bisect_left(right, (lo,))
        while True:
            hi, suffix = right[idx % len(right)]
            k = (hi-lo) % 2**505
            if k >= 2**486:
                break
            yield r + (k << 504), left+suffix
            idx += 1


def reference():
    # Extend join.py's first-hit lookup by walking to the first miss.
    from astra import join
    m = 2**1009
    vals = join.contributions(12)
    right = sorted(join.halves(vals[6:], m))
    for a, i in join.halves(vals[:6], m):
        idx = bisect_left(right, ((-a-2**1008) % m,))
        while True:
            b, j = right[idx % len(right)]
            x = (a+b+2**1008) % m
            if x >= 2**990:
                break
            yield x, join.word(i, 6)+join.word(j, 6)
            idx += 1


if __name__ == '__main__':
    pairs = sorted(lifted())
    assert pairs == sorted(reference())
    assert len(pairs) == len(dict(pairs))
    for x, word in pairs:
        follow(x, sum((G[int(i)] for i in word), ()))
    print("matched and replayed", len(pairs))
    print("exponent all avoiding-60 containing-60")
    for p in POWERS[:-1]:
        total = sum(x < 1 << p for x, w in pairs)
        bad = sum(x < 1 << p and '60' in w for x, w in pairs)
        print(p, total, total-bad, bad)
    counts = [1]*7
    for _ in range(11):
        counts = [sum(counts[:6])] + [sum(counts)]*6
    print(1009, 7**12, sum(counts), 7**12-sum(counts))
