"""Rational enclosures, integer crossing checks and binary-prefix replay."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from runpy import run_path


def constants():
    lib = run_path(str(Path(__file__).with_name("constants.py")))
    distinct, ratio = lib["distinct"], lib["ratio"]
    pos = [lib[k] for k in ("a", "b", "z", "c", "d")]
    unit = Q(1, 10**6)
    s = Q("5.216") * unit
    assert s*s > Q("2.72e-11")
    delta, a0 = 101*unit, Q("100.337")*unit
    w = delta-a0

    def extremes(t):
        *part, last = [x + (i-3)*s*t for i, x in enumerate(pos)]
        left, right = last-delta, last-a0
        return (distinct(*part, last), distinct(*part, left, right),
                distinct(*part[:3], left, right, last), distinct(*part[:3]))

    den = extremes(-1)[0]
    _, six, tail, three = extremes(1)
    p6 = ratio(six, den)[1]
    late = ratio(tail, den)[1]
    assert p6 < Q(".0039874e-6")
    assert late < Q("6.28e-16")
    assert 4*lib["mh"]**3 < 9*lib["pl"]*Q(".036")**2
    extra = ratio(three, den)[1] * Q(".036") * w**3
    assert extra < Q("1.4e-17")

    def factors(t):
        *part, last = pos
        part = [x + t*s for x in part]
        left, right = last-delta, last-a0
        full = distinct(*part, last)
        larger = distinct(*part, right)
        return ratio(larger, full), ratio(distinct(*part, left), larger)

    low, high = factors(-1), factors(1)
    lower = high[0][0]*(1-low[1][1])
    upper = low[0][1]*(1-high[1][0])
    assert high[0][0]*high[1][0] > 1-403*unit
    assert Q("2.63873136") < lower/unit < upper/unit < Q("2.6387731")
    assert (lower - late - extra)/unit > Q("2.63873135")
    assert (upper + p6)/unit < Q("2.642761")
    assert lower/(4*w) > Q(".99499")
    assert upper/(4*w*(1-403*unit)) < Q(".99542")
    assert (4*w*Q(".75")+p6)/unit < Q("1.993")
    # Square-root recurrence and the enlarged span.
    assert 8*Q(".989")**190 < 1
    assert (Q(17,16)+Q("1.73206"))**2 < 8*Q(".989")**2
    assert Q("1.73206")**2 > 3
    assert 50*Q("2.8")*w < a0
    assert Q("1.58") < lib["al"] and lib["ah"] < Q("1.6")
    assert (40*lib["mh"]-1)/lib["al"] < Q("4.7")
    assert Q(".8") > lib["u2"]
    print("Rational checks passed. Decimal displays only")
    print("signed difference ppm", float(lower/unit), float(upper/unit))
    print("six-position correction ppm <=", float(p6/unit))
    print("two meeting exceptions <=", float(late), float(extra))
    print("prefix bias interval", float(lower/(4*w)), float(upper/(4*w*(1-403*unit))))


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def hit(x, h):
    for _ in range(h):
        if x == 1:
            return 1
        x = step(x)
    return int(x == 1)


def binary():
    # Short deadlines give a nonempty test without any permanent labels.
    cases = 0
    for clock in (0, 1, 4, 9, 18, 31):
        for floor in (4, 7, 11, 17):
            parents = list(range(floor, 2*floor))
            # Filter using only parent and earlier digits.
            parents = [x for x in parents if x % 3 or hit(x//2, clock)]
            initial = Q(sum(hit(x, clock) for x in parents), len(parents))
            prev = initial
            total = even = Q(0)
            for i in range(1, 9):
                children = [2*x+b for x in parents for b in (0, 1)]
                wins = [hit(x, clock+i) for x in children]
                current = Q(sum(wins), len(children))
                even_i = Q(sum(wins[::2]), len(children))
                assert 2*even_i == prev
                total += current
                even += even_i
                assert total-2*even == current-initial
                parents, prev = children, current
                cases += 1
    for x, y, z in product((0, 1), repeat=3):
        assert z*(1-x)*y <= y-x + x*(1-y)
    print(cases, "binary prefix levels and all endpoint assignments checked")


def five_prefixes():
    # Small deadlines, testing the order of sampling and conditioning.
    def eligible(v, bits):
        return [hit(v >> (bits-k), 27+k) for k in (4, 6, 8, 10)] == [1, 0, 1, 0]

    totals = []
    evens = []
    for k in range(11, 17):
        hits = [v for v in range(2**(k-1), 2**k)
                if eligible(v, k) and hit(v, 27+k)]
        totals.append(Q(len(hits), 2**(k-1)))
        evens.append(Q(sum(v % 2 == 0 for v in hits), 2**(k-1)))
    assert totals[:-1] == [2*e for e in evens[1:]]
    psi = sum(evens[1:])/sum(totals[1:])
    assert Q(1, 2) - psi == (totals[-1]-totals[0])/(2*sum(totals[1:]))
    print("Small five-prefix replay, conditional even fraction", psi)


def crossings():
    count = 0
    for n in range(1, 9):
        for center in (1009, 2111, 104729, 123457):
            base = center - (center % 2**n)
            assert center-base < 2**n
            x = base
            for _ in range(n):
                assert x % 2 == 0
                x = step(x)
            assert x == center//2**n
            seen = {}
            for start in range(center-2**n, center+2**n+1):
                value = start
                power = 1
                rank = 0
                for t in range(1, 512):
                    rank += value % 2
                    power *= 3 if value % 2 else 1
                    value = step(value)
                    if 2**t < power*2**n:
                        continue
                    assert 2**t < power*2**(n+1)
                    assert t <= n+2*rank
                    assert seen.setdefault(t, rank) == rank
                    assert 3*abs(value*2**t-power*center) <= (3+t)*2**t
                    count += 1
                    break
                else:
                    raise AssertionError("increase replay horizon")
    print(count, "first crossings checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    constants()
    binary()
    five_prefixes()
    crossings()
