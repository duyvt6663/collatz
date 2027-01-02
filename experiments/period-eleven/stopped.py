"""Finite checks for Stopped.md. No probabilistic limit is tested here."""

from fractions import Fraction as Q
from itertools import product


def squares():
    cases = 0
    grid = [Q(j, 3) for j in range(4)]
    for a, *row in product(grid, repeat=5):
        for x in (Q(1, 2), Q(3, 2), Q(2), Q(3), Q(13, 4), Q(5)):
            for e in (Q(0), Q(1, 4), Q(1, 3)):
                d = max(0, x*(1-a-e)-1)
                fill = score = error = Q(0)
                for p in row:
                    prev = fill
                    fill += p
                    gain = fill if fill < x*(p-a) else 0
                    loss = 0
                    if prev < x:
                        loss = x*e if p <= e or 1-e <= p else min(fill, x)
                    score += 2*gain
                    error += 2*loss
                    lower = min(fill, d)**2
                    upper = min(fill, x)**2+min(fill, x)
                    assert lower-error <= score <= upper+error
                    assert 0 <= score/x**2 <= 2*min(fill/x, 1-a)
                    cases += 1
    print(cases, "clipped square and stopped count checks")


def step(v):
    return (3*v+1)//2 if v % 2 else v//2


def path(v, n):
    out = [v]
    for _ in range(n):
        out.append(step(out[-1]))
    return out


def tags():
    cnt = 0
    for z in range(1, 65):
        seed = 4*z+1
        w = z
        for j in range(1, 13):
            w = 9*w+2
            assert w == 9**j*z+(9**j-1)//4
            for k in (2*j-1, 2*j):
                assert step(step(3**k*seed-1)) == w
                for e in (2*k, 2*k+1):
                    assert (e//2+1)//2 == j
                cnt += 1
    print(cnt, "paired affine projections")


def windows():
    cases = 0
    for u in product((0, 1), repeat=12):
        for w in range(1, 5):
            last = 5
            accepted = []
            for i in range(len(u)-last-w):
                if (u[i], u[i+1], u[i+2], u[i+4]) == (1, 0, 1, 0):
                    accepted.append(i+last)
            direct = sum(not u[i] and any(u[i+1:i+w+1]) for i in accepted)
            run = set()
            start = 0
            for j, b in enumerate(u):
                if b:
                    run.update(range(max(start, j-w), j))
                    start = j+1
            assert direct == len(run.intersection(accepted))
            chosen = []
            hits = sorted(run.intersection(accepted))
            for i in hits:
                if not chosen or i >= chosen[-1]+3:
                    chosen.append(i)
            assert len(hits) <= 3*len(chosen)
            assert all(any(j <= i < j+3 for j in chosen) for i in hits)
            cases += 1
    print(cases, "sliding counts and greedy covers")


def finite_example():
    # Illustrative offsets and deadlines, separate from the scaling test.
    bits = (1, 0, 1, 0, 0, 1)
    y = 8293
    d, slack = 246, 3
    yes, no = [], []
    for h in (16, 28):
        times = []
        for k, bit in zip((0, 1, 2, 4, 6, 7), bits):
            trajectory = path(y*3**(h+k), 340)
            t = trajectory.index(1)
            assert t <= d-slack if bit else t > d
            (yes if bit else no).append(trajectory)
            times.append(t)
        print("h =", h, "first arrivals", times)
    for hit in yes:
        for miss in no:
            for j, v in enumerate(miss[:d]):
                assert v not in hit[max(0, j-slack):]
    print(len(yes)*len(no), "cross-outcome pairs checked at unequal ages")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    squares()
    tags()
    windows()
    finite_example()
