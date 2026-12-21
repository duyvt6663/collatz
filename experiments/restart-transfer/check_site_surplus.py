"""Finite arithmetic for SiteSurplus. Illustrative floors and enlarged boxes."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor


def step(x):
    return x//2 if x%2 == 0 else (3*x+1)//2


def site(x, r):
    if x <= r:
        return True
    h = x.bit_length()-1
    odd = 0
    for i in range(1, h+1):
        odd += x%2
        if 10000*odd <= 6309*i:
            return False
        x = step(x)
    return True


@lru_cache(None)
def record(x, r):
    if site(x, r):
        return (x, 0)
    v, t = record(step(x), r)
    return (v, t+1)


def round_counts(rows):
    """Exact transportation rounding with one dummy row for column slack."""
    values = {}
    sums = Counter()
    for i, (count, entries) in enumerate(rows):
        for v, n in entries.items():
            values[i, v] = F(count*n, sum(entries.values()))
            sums[v] += values[i, v]
    for v, s in sums.items():
        values[-1, v] = ceil(s)-s
    # Both margins now take integer values, so fractional edges contain a cycle.
    graph = defaultdict(set)
    for (i, v), x in values.items():
        if x.denominator > 1:
            graph[i].add(v)
            graph[v].add(i)
    while graph:
        path, seen = [], {}
        node = next(iter(graph))
        while node not in seen:
            seen[node] = len(path)
            path.append(node)
            node = next(y for y in graph[node] if len(path)<2 or y != path[-2])
        cycle = path[seen[node]:]+[node]
        edges = [(i, v) if isinstance(i, int) else (v, i)
                 for i, v in zip(cycle, cycle[1:])]
        assert len(edges)%2 == 0
        eps = min(ceil(values[e])-values[e] if j%2 == 0
                  else values[e]-floor(values[e]) for j, e in enumerate(edges))
        for j, e in enumerate(edges):
            values[e] += eps if j%2 == 0 else -eps
            if values[e].denominator == 1:
                for a, b in (e, e[::-1]):
                    graph[a].remove(b)
                    if not graph[a]:
                        del graph[a]
    totals = Counter()
    for i, (count, entries) in enumerate(rows):
        assert sum(values[i, v] for v in entries) == count
        for v, n in entries.items():
            assert 0 <= values[i, v] <= n
            totals[v] += values[i, v]
    assert all(floor(s) <= totals[v] <= ceil(s) for v, s in sums.items())


def check(K, r):
    length = 2**(K-K//2)
    left, right = [], []
    # Widen the box to every positive order for a nonempty finite replay.
    for a in range(2**K, 2**(K+1), length):
        p, q = Counter(), Counter()
        for z in range(a, a+length):
            v = record(z, r)
            w = record(3*z+2, r)
            if v[0] == r:
                p[v] += 1
            if w[0] != r:
                q[w] += 1
        D = sum(p.values())+sum(q.values())-length
        if D>0:
            left.append((D, p))
            right.append((D, q))
    round_counts(left)
    round_counts(right)
    # Also match exact records and then sites on the actual N5249 progression.
    A, B = Counter(), Counter()
    for a in range(2**K+(5651-2**K)%6561, 2**(K+1), 6561):
        A[record(a, r)] += 1
        B[record(3*a+2, r)] += 1
    def sites(records):
        out = Counter()
        for (v, _), m in records.items():
            out[v] += m
        return out
    common = A & B
    X, Y = sites(A-common), sites(B-common)
    assert sum((X-Y).values()) == sum((Y-X).values())
    assert (X-Y, Y-X) == (sites(A)-sites(B), sites(B)-sites(A))
    return len(left), sum(t for t, _ in left), sum(A.values())


if __name__ == "__main__":
    total = [0, 0, 0]
    for K, r in [(14, 16), (15, 16), (16, 65536), (17, 65536)]:
        total = [a+b for a, b in zip(total, check(K, r))]
        record.cache_clear()
    assert min(total)>0
    print("Positive-order blocks, rounded surplus per arm, progression pairs:", total)
