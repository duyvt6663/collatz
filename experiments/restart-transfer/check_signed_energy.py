"""Finite checks for SignedEnergy, WideParity and SparseCounts.

Distances and congruences are integral. The bounds with exponential weights
are evaluated in floating point on completely enumerated block words.
"""
from collections import Counter
from itertools import combinations, product
from math import exp, log2, prod


def center(v, m):
    return (v + m // 2) % m - m // 2


def coding():
    totals = Counter()
    for values, modulus, multipliers in (
        ((-7, -2, 1, 5), 127, (1, 3, 17, 33)),
        ((0, 1, 4, 7), 128, (1, 8, 32)),
        ((-1, 1, 3), 192, (2, 9, 62)),
    ):
        for x, y in combinations(values, 2):
            assert max(14 * abs(center((x - y) * r, modulus)) for r in multipliers) >= modulus
        cells = {tuple((16 * r * v + modulus // 2) // modulus % 16
                       for r in multipliers) for v in values}
        assert len(cells) == len(values)
        for l in (2, 3, 4):
            count = (2 * len(values)) ** l
            for r in multipliers:
                second = sum(center(r * v, modulus) ** 2 for v in values)
                visible = hidden = sq_sum = 0
                for sample in product(values, repeat=l):
                    x = [center(r * v, modulus) for v in sample]
                    orig = [(16 * v + modulus // 2) // modulus % 16 for v in x]
                    outsiders = [(j, c) for j, c in enumerate(orig) if c]
                    for signs in product((-1, 1), repeat=l):
                        v_sum = sum(v * s for v, s in zip(sample, signs))
                        y = sum(v * s for v, s in zip(x, signs))
                        assert (v_sum * r - y) % modulus == 0
                        sq_sum += y * y
                        vis = 64 * abs(center(r * v_sum, modulus)) >= modulus
                        hid = bool(not vis and outsiders)
                        visible += vis
                        hidden += hid
                        out = [0] * l
                        if vis or hid:
                            for j, c in outsiders:
                                out[j] = c
                                if hid:
                                    assert 32 * abs(x[j]) >= modulus
                                    rest = y - x[j] * signs[j]
                                    assert 64 * abs(center(rest, modulus)) >= modulus
                        assert out == orig
                        totals["samples"] += 1
                den = len(values) * modulus**2
                assert sq_sum * len(values) == l * second * count
                assert visible * den <= 4096 * l * second * count
                assert hidden * den**2 <= 1024 * 4096 * l * (l-1) * second**2 * count
                totals["hidden"] += hidden
                totals["visible"] += visible
                totals["variance"] += 1
    assert totals["hidden"] and totals["visible"]
    return totals


def spacing():
    totals = Counter()
    for h in (1, 2, 3):
        H = 128 * h
        m = 1 << (H - 2 * h)
        period = 1 << (H - 2 * h - 2)
        for base in (0, period, 11 * period):
            hits = []
            for t in range(H // 4 + 1):
                k = base + t
                mult = pow(3, k + 1, m)
                for u in range(-min(32, 1 << (3 * h)), min(32, 1 << (3 * h)) + 1):
                    v = center(mult * u, m)
                    if 0 < abs(v) <= 1 << (5 * h):
                        hits.append((k, u, v))
            for (k, u, v), (j, w, s) in combinations(hits, 2):
                assert 3 ** (j-k) * w * v == u * s
                assert j - k <= 8 * h
                totals["witness pairs"] += 1
                totals["both even"] += int(u % 2 == w % 2 == 0)
                totals["different counts"] += int(j != k)
    assert totals["different counts"] and totals["both even"]
    return totals


def block_energy(n, i, k, word, q, v):
    a = z = 0.
    seen = False
    for e in word:
        m = 1 << (n - i)
        w = center(2 * v * pow(q * 3 ** (k + 1), -1, m), m)
        seen |= 14 * abs(w) >= m
        a += (w / m) ** 2
        if e == 1:
            z += (w / m) ** 2
        i += 2
        k += e
    return a, z, seen


def block_checks():
    totals = Counter()
    J, r = 3, 2
    words = list(product(range(3), repeat=r))
    frequencies = (1, 2, 3, 4)
    costs = Counter()
    for n, q, rho in product((12, 15, 18), (1, 5, 9), (.5, 1 / log2(3))):
        p = ((1-rho)**2, 2*rho*(1-rho), rho**2)
        prob = {w: prod(p[e] for e in w) for w in words}
        u = .7
        a0 = p[1] * (1-exp(-2*u))
        rec = {}
        for j in range(J):
            for k in range(2 * r * j + 1):
                first = 2*r*j
                one = {(w, v): block_energy(n, first, k, w, q, v)
                       for w in words for v in frequencies}
                good = {w: all(one[w, v][2] for v in frequencies) for w in words}
                for v in frequencies:
                    moment = sum(prob[w] * exp(-2*u*one[w, v][1] + a0*one[w, v][0])
                                 for w in words)
                    assert moment <= 1 + 1e-12
                    totals["predictable bounds"] += 1
                    upper = sum(prob[w] * exp(-a0*J*one[w, v][0]/2)
                                for w in words if good[w])
                    for t in range(2*r+1):
                        x = sum(prob[w] * exp(-u*one[w, v][1]) for w in words
                                if good[w] and sum(w) == t)
                        assert x ** J <= upper + 1e-12
                        totals["power bounds"] += 1
                        costs[j, k, t, v] = x
                    for w in words:
                        rec[j, k, w, v] = exp(-u*one[w, v][1]) * good[w]
        direct = Counter()
        for path in product(words, repeat=J):
            vec = tuple(map(sum, path))
            for v in frequencies:
                direct[vec, v] += prod(prob[w] * rec[j, sum(vec[:j]), w, v]
                                       for j, w in enumerate(path))
        for vec in product(range(2*r+1), repeat=J):
            rows = [[costs[j, sum(vec[:j]), vec[j], v] for v in frequencies]
                    for j in range(J)]
            for a, v in enumerate(frequencies):
                x = prod(row[a] for row in rows)
                assert abs(x - direct[vec, v]) < 1e-12
                totals["factored totals"] += 1
                totals["positive"] += int(x > 0)
            lhs = sum(direct[vec, v] for v in frequencies)
            rhs = prod(sum(x ** J for x in row) ** (1/J) for row in rows)
            assert lhs <= rhs + 1e-12
            totals["Holder"] += 1
    assert 0 < totals["positive"] < totals["factored totals"]
    return totals


if __name__ == "__main__":
    print("Signed lists", dict(coding()))
    print("Short fractions", dict(spacing()))
    print("Block sums", dict(block_checks()))
