"""Finite tests for the nearby-repetition argument. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def step(x):
    return (x*(1+2*(x % 2)) + x % 2)//2


def word(x, n):
    w = 0
    for i in range(n):
        w |= (x % 2) << i
        x = step(x)
    return w


def comparisons():
    tests = 0
    for a, b, x, y in [(1, 1, 17, 103), (3**9, 1, 11, 19),
                       (1, 3**11, 2**135, 3**50+1), (9, 27, 145, 81)]:
        for p in range(2, 10):
            values = [(word(x+a*j, p), word(y+b*j, p)) for j in range(1 << p)]
            for i, k in product(range(p), repeat=2):
                if i == k:
                    continue
                n = p - max(i, k)
                counts = Counter(((u >> i) ^ (v >> k)) % (1 << n) for u, v in values)
                assert len(counts) == 1 << n and set(counts.values()) == {1 << (p-n)}
                tests += 1
    print("Unequal-date histograms", tests)


def valuation(n):
    assert n > 0
    return (n & -n).bit_length()-1


def waiting():
    for k in range(1, 1025):
        assert valuation(3**k-1) == (1 if k % 2 else 2+valuation(k))
    for j in range(1, 48):
        s = valuation(3**j-1)
        for u in range(-150, 151, 2):
            a, b = abs(u//2), abs((3*u+1-3**j)//2)
            if u and valuation(abs(u)) < s:
                assert valuation(a) == valuation(b) == valuation(abs(u))-1
            else:
                assert sum(bool(x) and valuation(x) == s-1 for x in (a, b)) == 1
    for r in range(1, 12):
        q = 1 << r
        f = [40*r] + [1 if j % 2 else 2+valuation(j) for j in range(1, q)]
        mean = Fraction(sum(f), q)
        assert mean == Fraction(5, 2) + Fraction(f[0]-r-3, q)
        grad = [Fraction(0)]
        for j in range(q):
            grad.append(grad[-1] - 2*(f[j]-mean))
        assert grad[-1] == 0
        avg = sum(grad[:-1])/q
        v = [Fraction(0)]
        for g in grad[1:]:
            v.append(v[-1]+g-avg)
        assert v[-1] == 0
        for j in range(q):
            assert 2*v[j]-v[(j+1) % q]-v[(j-1) % q] == 2*(f[j]-mean)
    print("Valuations, waiting steps and periodic Poisson equations passed")


def shift_bound():
    tests = 0
    for mask in range(1 << 10):
        S = {x for x in range(10) if mask & (1 << x)}
        for D in range(1, 11):
            for F in ({0}, {0, 1, 3}):
                R = max((sum(x+j in S for x in S) for j in range(D) if j not in F),
                        default=0)
                assert len(S) <= (1+len(F))*((10+D-1)//D)+D*R
                tests += 1
    # Check the iterative choice including the signed-sum exclusions.
    S = {x for x in range(2048) if (x*x+3*x) % 13 < 10}
    sums = {0}
    dirs = []
    for _ in range(5):
        forbidden = {a-b for a, b in product(sums, repeat=2)}
        j = max((j for j in range(1, 128) if j not in forbidden),
                key=lambda k: sum(x+k in S for x in S))
        S = {x for x in S if x+j in S}
        dirs.append(j)
        sums |= {a+j for a in sums}
        assert S and len(sums) == 2**len(dirs)
    assert all(((min(S)+y)**2+3*(min(S)+y)) % 13 < 10 for y in sums)
    print("Shift bounds", tests, "and five directions", dirs)


def first(x, power):
    v, rank, num = x, 0, 0
    for t in range(400):
        assert (v << t) == 3**rank*x + num
        if 1 << t >= 3**rank << power:
            assert 1 << t < 3**rank << (power+1)
            return t, rank, v, (4*num) >> t
        p = v % 2
        v, rank, num = step(v), rank+p, 3**p*num + (p << t)
    raise AssertionError("test crossed its finite horizon")


def collapse():
    shifts = (1, 4, 45)
    data = {}
    for bits in product(range(2), repeat=3):
        h = 75298 + sum(a*b for a, b in zip(bits, shifts))
        x = 1+64*h
        t, i, z, _ = first(x, 1)
        s, j, w, _ = first(3*x, 1)
        assert (t, i, z) == (6, 3, 1+27*h)
        assert (s, j, w) == (5, 2, 1+54*h)
        assert w == 2*z-1
        assert first(x, 18) == (85, 42, 14, 1)
        assert first(3*x, 18) == (80, 39, 49, 2)
        data[bits] = z, w
    for i, d in enumerate(shifts):
        for bits, (z, w) in data.items():
            if not bits[i]:
                v = bits[:i]+(1,)+bits[i+1:]
                assert data[v] == (z+27*d, w+54*d)
    for role, t, k, target in [(0, 79, 39, 14), (1, 75, 37, 49)]:
        hist = [word(v[role], t) for v in data.values()]
        assert len(set(hist)) == 8 and all(b.bit_count() == k for b in hist)
        for pair in data.values():
            u = pair[role]
            for _ in range(t):
                u = step(u)
            assert u == target
        v = target
        for _ in range(250):
            if v == 1:
                break
            v = step(v)
        assert v == 1
        print("Eight distinct endpoints merge after", t, "steps and", k,
              "odd departures at", target, "which reaches 1")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert 10*5001 > 50000 and 12*8 < 20*5 and 12*4 < 10*5
    assert 3**63090 < 2**99996
    assert 6309**63090 * 3691**36910 * 2**94999 > 10000**100000
    assert sum(comb(1 << 25, i) for i in range(2)) <= 1 << 27
    comparisons()
    waiting()
    shift_bound()
    collapse()
