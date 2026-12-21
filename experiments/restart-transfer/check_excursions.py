"""Check the numerical implications and finite excursion matching in Excursions.md."""

from fractions import Fraction as F


def check_exponents():
    s_plus, d_plus = F(1, 5), F(303, 1000)
    beta = F(2113, 2384)
    rows = [
        (468, 168, F(9017, 11250), F(268, 135), F(19, 6), F(1, 384)),
        (547, 132, F(46447, 57000), F(347, 171), F(151, 44), F(1, 42)),
        (875, 5, beta, F(675, 298), F(25), F(1, 8)),
    ]
    for a, b, alpha, left, right, theta in rows:
        s, d = F(a, 1000), F(b, 1000)
        assert alpha == (s*d_plus - d*s_plus)/(d_plus - d) > F(4, 5)
        assert left == (s-s_plus)/(d_plus-d)
        assert F("1.98") < left*(1-theta)
        assert 1-right*d == s < beta
        print("Many targets", theta, alpha, "time margin", left*(1-theta)-F("1.98"))
    for index, theta, low, high in (
        (0, F(1, 20000), F("1.985"), F("3.17")),
        (0, F(1, 1000), F("1.98"), F("3.17")),
        (2, F(9, 100), F("2.05"), F(41)),
    ):
        a, b, alpha, left, _, _ = rows[index]
        s, d = F(a, 1000), F(b, 1000)
        assert low < left*(1-theta)
        assert 1-high*d < s*(1-theta)
        assert alpha*(1-theta) > F(4, 5)
        print("One target suffices", theta, "surplus exponent", alpha*(1-theta)-F(4, 5))
    a, b, alpha, _, _, theta = rows[0]
    x = F(4, 5) - alpha*(1-theta)
    y = 1-F("3.17")*F(b, 1000)-F(a, 1000)*(1-theta)
    assert x == F(2489, 4320000) < y == F(527, 800000)
    assert beta*(theta-F(".00186")) > y


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def candidates(h, v):
    for j in range(3, 9):
        if (v << j) % 9 in (4, 7):
            r = ((v << j)-1)//3
            assert h < r < 86*h and r % 2 and r % 3
            x = r
            for t in range(j):
                assert x > h and (x % 2 == 1) == (t == 0)
                x = step(x)
            assert x == v
            yield r


def check_excursions(h):
    labels = {x for x in range(1, int(h)+1) if 2*x > h and x % 3}
    odds = {a for a in range(1, int(h)+1, 2) if a % 3}
    assert {v//(v & -v) for v in labels} == odds
    assert len(labels) == len(odds)
    roots = {r: v for v in labels for r in candidates(h, v)}
    assert len(roots) == 2*len(labels)
    durations = {}
    for v in labels:
        x = v
        for t in range(1000):
            if x == 1:
                durations[v] = t
                break
            x = step(x)
        assert v in durations
    # Every discarded root lies on an excursion from such an m.
    dirty = {}
    for m in range(1, int(h)+1):
        if not m % 3 or step(m) <= h:
            continue
        assert m in labels
        x, seen = step(m), []
        while x > h:
            if x in roots:
                seen.append(x)
            x = step(x)
        assert len(seen) <= 1 and x in labels
        if seen:
            r = seen[0]
            assert roots[r] == x and durations[m] > durations[x]
            dirty[r] = m
    assert len(set(dirty.values())) == len(dirty)
    for deadline in (-1, 0, 4, 7, 12, 20, 64, 96, 200):
        selected = {v for v in labels if durations[v] > deadline}
        marked = {r for r, v in roots.items() if v in selected}
        assert {dirty[r] for r in marked if r in dirty} <= selected
        assert len(marked - dirty.keys()) >= len(selected)
    return len(roots), len(dirty)


if __name__ == "__main__":
    assert __debug__
    check_exponents()
    cutoffs = [F(i, 2) for i in range(8, 513)] + [512, 1024, 8192]
    cases = [check_excursions(h) for h in cutoffs]
    print(len(cases), "cutoffs,", sum(r for r, _ in cases), "roots,",
          sum(d for _, d in cases), "discarded")
    assert sum(d for _, d in cases) > 0
