"""Deterministic replay for LeadDates.md. Does not test limiting laws or the box."""
from fractions import Fraction
from random import Random


def path(x, n):
    states, odds = [x], [0]
    for _ in range(n):
        odd = x & 1
        x = (3 * x + 1) // 2 if odd else x // 2
        states.append(x)
        odds.append(odds[-1] + odd)
    return states, odds


def entry(states, odds, end):
    # None when the prefix so far cannot decide the first site.
    for j, y in enumerate(states[: end + 1]):
        if y <= 65536:
            return j
        length = y.bit_length() - 1
        for t in range(1, length + 1):
            if j + t > end:
                return None
            if 10000 * (odds[j + t] - odds[j]) <= 6309 * t:
                break
        else:
            return j
    return None


def correction(states, n):
    result = Fraction(1)
    for x in states[:n]:
        if x & 1:
            result *= Fraction(3 * x + 1, 3 * x)
    return result


def check(a, k, totals):
    end = 5 * k
    paths = [path(x, 8 * k + 2000) for x in (a, 3 * a + 2)]
    dates = []
    for states, odds in paths:
        b = odds[end]
        assert (3**b > 2 ** (4 * k)) <= (100 * b > 251 * k)
        assert Fraction(3**b, 2 ** (4 * k)) == (
            Fraction(states[end] * 2**k, states[0]) / correction(states, end)
        )
        s = entry(states, odds, len(states) - 1)
        assert s is not None
        v = states[s]
        dates.append(s)
        bounded = entry(states, odds, end)
        assert bounded is None or bounded == s
        if s + v.bit_length() - 1 <= end:
            assert bounded == s
        if s <= end:
            b = odds[end] - odds[s]
            assert b == path(v, end - s)[1][-1]
            totals[int(3**b > 2 ** (end - s))] += 1
    s0, s1 = dates
    if not (s0 < s1 <= end):
        return
    (x, j), (y, h) = paths
    gap = 1 + h[s1] - j[s1]
    ratio = (Fraction(y[s1], x[s0]) * Fraction(3 * a, 3 * a + 2)
             * correction(x, s0) / correction(y, s1)
             * Fraction(2 ** (s1 - s0), 3 ** (j[s1] - j[s0])))
    assert ratio == Fraction(3) ** gap
    totals[2] += 1
    if min(1 + h[i] - j[i] for i in range(k + 1)) > 0:
        totals[3] += 1
        if gap <= 0:
            assert any(1 + h[i] == j[i] for i in range(k + 1, s1 + 1))
            totals[4] += 1


if __name__ == "__main__":
    assert 3**200 < 2**317 and 10**4 < 2**7 * 3**4
    assert (5 - Fraction(400, 83)) / 14 > Fraction(1, 100)
    assert 251 * 317 < 400 * 200
    rng = Random(5458)
    counts = [0] * 5
    for k in (18, 32, 64, 96):
        for _ in range(250):
            a = rng.randrange(1 << k, 1 << (k + 1))
            check(a, k, counts)
    assert all(counts)
    print("minus, plus, ordered identities, strict leads, lost leads", counts)
