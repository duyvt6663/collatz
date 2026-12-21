"""Exact tests of the time cuts, first hits and inverse paths in Fast.md."""
from fractions import Fraction as F
from collections import Counter


def step(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def binary_cost(x):
    return (x & -x).bit_length()-1


def inverse_path(root, gaps):
    v = root
    for j in gaps:
        u, rem = divmod((v << j)-1, 3)
        assert not rem and u % 2 and u % 3 and binary_cost(3*u+1) == j
        v = u
    return v


def first_crossing(z, bound, deadline):
    hits = []
    x = z
    seen = set()
    while x > bound and len(hits) < deadline:
        assert x not in seen and x % 3
        seen.add(x)
        hits.append(x)
        x = step(x)
    if x > bound:
        return None
    cost = len(hits)
    extra = binary_cost(x)
    for _ in range(extra):
        hits.append(x)
        x //= 2
    assert x % 2 and x % 3 and x <= bound and (x << extra) <= bound
    assert all(v > bound for v in hits[:cost])
    assert len(set(hits+[x])) == len(hits)+1
    odd = [i for i, v in enumerate(hits) if v % 2]+[len(hits)]
    gaps = [b-a for a, b in zip(odd, odd[1:])]
    assert inverse_path(x, reversed(gaps)) == z
    assert sum(gaps) == cost+extra
    return cost, extra


def exponents():
    s, d = F(1, 5), F(303, 1000)
    cap = s+d*F('1.98')
    assert cap == F('0.79994')
    assert cap+(1-s)/20000 == F('0.79998') < F(4, 5)
    assert 1-s-F(8, 3)*d == -F('.008')
    assert F('2.05') < F(675, 298)*F('.91')
    assert F(4, 5) < F(2113, 2384)*F('.91')
    assert F(4, 5) < F(9017, 11250)
    D = 1 << 30
    assert (1-F(136, D))/(1-F(1, 2*D)) < 1-F(68, D)
    assert D == 64**5
    # Integer bounds used in Incoming.md.
    assert D**2*3*4 < 78327678674*2**29
    assert 436419309 < 2**10*485767 and 651140401 < 8*86663111
    assert F(38*303+9*5, 298) < 39 and 37*F(2113, 2384) < 33


if __name__ == '__main__':
    exponents()
    counts = Counter()
    for b in (12, 15, 18, 21, 24):
        y = 1 << b
        for z in range(y+1+(535-y-1) % 576, 2*y+1, 576):
            for h in (b, 1 << (b//3), 1 << (b-2)):
                deadline = 99*b//50
                crossing = first_crossing(z, h, deadline)
                if crossing is None:
                    counts['late'] += 1
                    continue
                t, extra = crossing
                assert t <= deadline
                counts['even landing' if extra else 'odd landing'] += 1
    assert len(counts) == 3
    print('First entries and complete inverse paths', dict(counts))
