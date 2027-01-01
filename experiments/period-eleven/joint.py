"""Exact finite tests of the joint-family argument, Python 3.10+."""

from itertools import combinations_with_replacement, product


def step(state):
    r, x = state
    p = x % 2
    return r+p, (3**p*x+p)//2


def tag(x, rank, t):
    state = rank, x
    for _ in range(t):
        state = step(state)
    return state


def gaps(ranks):
    d = [y-x for x, y in zip(ranks, ranks[1:])]
    assert all(x >= 0 for x in d)
    return d


def energy(ranks):
    d = gaps(ranks)
    return sum(d)**2-sum(t*t for t in d)


def energy_check():
    cases = 0
    for length in range(1, 7):
        for ranks in combinations_with_replacement(range(7), length):
            uniq = sorted(set(ranks))
            e = energy(ranks)
            d = gaps(ranks)
            assert e == energy(uniq)
            assert (sum(d)-max(d, default=0))**2 <= e
            for bits in product(range(2), repeat=len(uniq)):
                child = [r+b for r, b in zip(uniq, bits)]
                other = [r+1-b for r, b in zip(uniq, bits)]
                assert energy(child)+energy(other) <= 2*e
                cases += 1
    print(cases, "ordered energy and complementary-child checks")


def is_cut(ranks, final):
    changes = 0
    for i, state in enumerate(final):
        if i and state != final[i-1]:
            changes += 1
            if ranks[i-1] == ranks[i] or changes > 1:
                return False
    return True


def charge(initial, t):
    # Record each deleted tie for a separate check at the final date.
    ranks = [r for r, _ in initial]
    ids = list(range(len(initial)))
    now = initial
    final = [tag(x, r, t) for r, x in initial]
    ties = []
    for i in range(t//2+1):
        kept = []
        for j in ids:
            if kept and now[j][0] == now[kept[-1]][0]:
                ties.append((kept[-1], j))
            else:
                kept.append(j)
        ids = kept
        if i < t//2:
            now = [step(z) for z in now]
    d = gaps([now[j][0] for j in ids])
    edges = list(zip(ids, ids[1:]))
    if d:
        edges.pop(d.index(max(d)))
    bad_tie = any(final[a] != final[b] for a, b in ties)
    bad_edge = any(final[a] != final[b] for a, b in edges)
    failure = not is_cut(ranks, final)
    if failure:
        assert bad_tie or bad_edge
    if len(ids) >= 3:
        assert not is_cut(ranks, now)
    return failure, failure and bad_tie and not bad_edge, failure and bad_edge and not bad_tie


def list_check():
    cases = failures = ties = links = 0
    for grid in [
        [(0, 0), (0, 1), (1, 0), (2, 0)],
        [(0, -2), (1, 0), (2, -1), (3, 2), (4, -1)],
        [(0, 0), (1, 1), (1, 2), (2, -3), (3, 1), (4, 0)],
    ]:
        for t in range(2, 11):
            for w in range(1 << t, 2 << t):
                initial = [(r, 3**r*w+c) for r, c in grid]
                fail, tie, link = charge(initial, t)
                failures += fail
                ties += tie
                links += link
                cases += 1
    assert failures > 0 and ties > 0 and links > 0
    print(cases, "lists,", failures, "cut failures,", ties, "charged only to ties,",
          links, "only to surviving links")


def example():
    u = 2836
    low, high = (7, 26), (10, 641)
    assert tag(u, 0, 18) == low and tag(3*u, 1, 18) == high
    # Negative powers and ternary rounding. No floating point is used.
    for j in range(-2, 3):
        center = (u*3**max(0, j))//3**max(0, -j)
        assert center == 3**(2+j)*(u//9)+(3**(2+j)*(u % 9))//9
        for c in range(-1, 2):
            x = center+c
            rank, _ = tag(x, j, 3)
            end = tag(x, j, 18)
            assert end == (low if rank <= 1 else high)
            if j:
                assert end == (low if j < 0 else high)
    for x, arrival in [(u, 26), (3*u, 53)]:
        assert tag(x, 0, arrival)[1] == 1
        assert all(tag(x, 0, i)[1] != 1 for i in range(arrival))
    print("15 starts, two adjusted tags, cut after rank 1. Both anchors reach 1.")


def band_check():
    cases = 0
    for radius in range(33):
        for rounding in range(3):
            for shift in range(-radius, radius+1):
                assert abs(3*shift-rounding) <= 3*radius+2
                cases += 1
    # (1+sqrt(3))/(2 sqrt(2)) + 1/(32 sqrt(2)) < 99/100.
    assert 1733**2 > 3*10**6 and 1414**2 < 2*10**6
    assert (17*1000+16*1733)*100 < 99*32*1414
    print(cases, "rounded tripling checks and the contraction margin")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    energy_check()
    list_check()
    example()
    band_check()
