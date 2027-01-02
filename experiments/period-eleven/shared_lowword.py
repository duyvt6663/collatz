"""Replay with only the first 8124 bits of X, using the Python standard library."""
from collections import Counter
from itertools import combinations
from random import Random

E, N = 1920, 8124
X = (Random(15809).getrandbits(E) + (Random(53).getrandbits(30000) << E)) % (1 << N)
offsets = range(-3, 5)


def walk(rank, x, steps):
    # At date t <= N the value for X + k*2^N is x + k*3^rank*2^(N-t).
    # Until t = N its parity is independent of k, proving this by induction.
    for _ in range(steps):
        if x & 1:
            rank += 1
            x = 3*x + 1
        x >>= 1
    return rank, x


if not __debug__:
    raise RuntimeError("Run without -O")
rows = {(j, i): walk(j, 3**j*X + i, E) for j in range(103) for i in offsets}
groups = Counter(rows.values())
states = sorted(groups)
sizes = [(r, groups[r, x]) for r, x in states]
assert sizes == [(929, 24), (973, 506), (1032, 204), (1060, 90)]
print("rank, multiplicity", sizes)

for trim, expected in [(0, [(5, 5), (5, 6), (8, 6)]),
                       (2, [(5, 4), (5, 4), (7, 4)]),
                       (5, [(2, 1), (0, 1), (3, 3)])]:
    counts = []
    for a, start in enumerate((0, 45, 84)):
        lo, hi = states[a:a+2]
        assert {rows[j, i] for j in range(start, start+19) for i in offsets} == {lo, hi}
        edges = Counter((rows[j, i], rows[j+1, 3*i])
                        for j in range(start+trim, start+18-trim)
                        for i in offsets if 3*i in offsets)
        counts.append((edges[lo, hi], edges[hi, lo]))
    assert counts == expected
    print("trim", trim, "up, down", counts)

first = {}
for t in range(E, N+1):
    for i, j in combinations(range(4), 2):
        (r, x), (s, y) = states[i], states[j]
        # Different ranks have strictly ordered values for every k >= 0.
        assert r == s or (r-s)*(x-y) > 0
        if x == y:
            first.setdefault((i, j), (t, r))
    if t < N:
        states = [walk(r, x, 1) for r, x in states]
assert first == {(i, j): (4831, 2451) if i == 2 else (7752, 3894) if j == 1
                 else (8118, 4079) for i, j in combinations(range(4), 2)}
assert len(set(states)) == 1 and states[0][0] == 4084
print("first merge (date, rank), groups indexed from 0", first)
print("at date", N, "all entries have rank", states[0][0], "and equal value")
