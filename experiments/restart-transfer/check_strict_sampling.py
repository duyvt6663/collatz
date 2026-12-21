"""Finite rank, word, clock, sampling and work-accounting checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

code = run_path(str(Path(__file__).with_name('strict_score.py')))
step = code['step']
evaluate = code['evaluate']
decode = code['decode']
classify = code['classify']
octave = code['Octave']
draws = code['draws']
estimate = code['estimate']


def direct(y, stop):
    if y <= 2 or y % 3 == 0:
        return None
    score = k = 0
    for j in range(stop+1):
        if j and score <= 0:
            return None
        if y == 4:
            return j, k
        k += y & 1
        score += (10000 if y & 1 else 0)-6309
        y = step(y)
    return -1, 0


def blocks():
    rng = Random(5677)
    count = hits = waiting = rejected = 0
    starts = list(range(1, 513))+[(1 << k)-1 for k in range(2, 99)]
    starts += [rng.getrandbits(k) or 1 for k in range(1, 600, 5)]
    for y in starts:
        for length in (1, 2, 3, 5, 12, 23, 72, 201):
            v = y
            bits = bytearray()
            for _ in range(length):
                bits.append(v & 1)
                v = step(v)
            assert evaluate(y, length) == (v, bits)
            assert decode(bits) == (1 << length)+(y % (1 << length))
            got = classify(y, length)
            assert got == direct(y, length)
            hits += got is not None and got[0] >= 0
            waiting += got == (-1, 0)
            rejected += got is None
            count += 1
    assert hits and waiting and rejected
    return count, hits, waiting, rejected


def ranks():
    totals = []
    for b in (17, 18):
        g = octave(b)
        actual = []
        # Independent enumeration of starts, using only the ordinary update.
        for x in range(1 << b, 2 << b):
            v, score, word = x, 0, 0
            for _ in range(b):
                bit = v & 1
                score += 10000*bit-6309
                if score <= 0:
                    break
                word = 2*word+bit
                v = step(v)
            else:
                actual.append((word, x))
        order = sorted(actual)
        assert len(order) == g.size
        assert all(g.get(j) == x for j, (_, x) in enumerate(order))
        totals.append(g.size)
    for b in (19, 37, 71, 131):
        g = octave(b)
        for rank in [0, 1, g.size//2, g.size-1]:
            x = g.get(rank)
            assert x.bit_length() == b+1 and code['strict'](evaluate(x, b)[1])
    return totals


def payments():
    # Test signed and positive estimates with unequal artificial charges.
    # This is an algebra check and uses no outcome hypothesis.
    cases = 0
    for b in (1, 2, 3):
        a = 1 << b
        entries = [(a+i, F(i+1, a), (-1)**i*F(i+1, a)) for i in range(a)]
        for mult in (1, 2, 3):
            r = draws(b, a, 0, mult)
            for col in (1, 2):
                target = sum(row[col]/row[0] for row in entries)
                expectation = second = F(0)
                for sample in product(range(a), repeat=r):
                    total = F(0)
                    for k in sample:
                        y, w, q = entries[k]
                        payment = a*w/(y*r)
                        assert payment <= F(1, mult)
                        if r > 1:
                            assert w <= 4*mult*payment
                        total += a*entries[k][col]/(y*r)
                    expectation += total/a**r
                    second += total**2/a**r
                    cases += 1
                assert expectation == target
                assert second-target**2 <= sum(row[1]/row[0] for row in entries)/mult
    return cases


def adaptive():
    # These cells deliberately have nonzero weights of both signs even
    # when the real small positive-trajectory delays would all be zero.
    def weights(y, n, length, stop):
        if y == 4:
            return F(0), F(-3, n)
        w = F(1, n)
        return w, (-1)**y*w
    n, bits, rng = 1024, 12, Random(5)
    # Check each stage's work and the two stopped estimates.
    mean = F(1, n)+sum(F(1, n*y) for y in range(1, 2**bits) if y != 4)
    sign = -F(3, 4*n)+sum(F((-1)**y, n*y) for y in range(1, 2**bits) if y != 4)
    s, d, used, j = estimate(n, bits, 8, 32, 3, rng, entry=weights)
    assert abs(s-mean) < mean/20 and abs(d-sign) < mean/20
    assert 0 < j < 10 and s*(2 << j) >= 1
    assert used == sum(1+sum(draws(b, 1 << b, stage, 3) for b in range(bits))
                       for stage in range(j+1))
    actual = estimate(64, 20, 18, 256, 2, Random(5677))
    assert actual[0] == F(1, 64)
    return used, j, actual[2:]


if __name__ == '__main__':
    print('Blocks, strict hits, waiting and rejected', blocks())
    print('All strict word ranks at 17 and 18 bits', ranks())
    print('Exact draws with replacement', payments())
    print('Adaptive replays', adaptive())
