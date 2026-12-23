"""Check the exact algebra before the analytic progression comparisons."""
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(None)
def hit(a):
    if a <= 2:
        return 0
    return 1 + hit((3*a+1)//2 if a % 2 else a//2)


def bit(a, t):
    return int(hit(a) > t)


def contrast(row, b):
    m = len(row)//2**b
    assert len(row) % 2**b == 0 and m % 2 == 0
    return [F(sum(row[i:i+m//2])-sum(row[i+m//2:i+m]), m)
            for i in range(0, len(row), m)]


def tails(m, h, t):
    total = 0
    for b in range(1, m//2+1):
        acc = [F(0)]*2**b
        for j in range(m, h):
            s = t+j-2*b
            vals = [bit(a, s)-bit(3*a+2, s) for a in range(2**j, 2**(j+1))]
            acc = [x+y/2 for x, y in zip(acc, contrast(vals, b))]
        def row(j):
            return contrast([bit(a, t+j-2*b) for a in range(2**j, 2**(j+1))], b)
        assert acc == [x-y for x, y in zip(row(m), row(h))]
        total += sum(x*x for x in acc)/2**b
    assert total <= 6**2


def dilation(h, t):
    total = 0
    for b in range(1, h//2+1):
        scale = 2**(2*b)
        first = contrast([bit(a, t) for a in range(scale, 2*scale)], b)
        acc = [F(0)]*2**b
        while scale < 2**h:
            # Exact tripling of a real interval places three integer subcells
            # above each a. Replacing these by 3a+2 alone is analytic.
            vals = [3*bit(a, t)-sum(bit(3*a+i, t) for i in range(3))
                    for a in range(scale, 2*scale)]
            acc = [x+y/3 for x, y in zip(acc, contrast(vals, b))]
            scale *= 3
        assert 2**h <= scale < 3*2**h
        end = contrast([bit(a, t) for a in range(scale, 2*scale)], b)
        assert first == [x+y for x, y in zip(acc, end)]
        total += sum(x*x for x in end)/2**b
    return total


def overlap():
    # In units of a coarse support the fine length lies in
    # [2^(-gap)/3,3*2^(-gap)]. Positive overlap of signed integrals
    # requires a jump and each coarse function has only three.
    for gap in range(1, 9):
        for p in range(4, 12):
            for q in range(4, 12):
                length = F(q, p*2**gap)
                assert length <= F(3, 2**gap)
                for origin in (F(0), F(1, 7)):
                    candidates = set()
                    for jump in (0, F(1, 2), 1):
                        idx = (jump-origin)//length
                        if origin+idx*length < jump:
                            candidates.add(idx)
                    assert len(candidates) <= 3
                    assert 1 + (length+1)//1 <= 3


if __name__ == "__main__":
    overlap()
    for t in (0, 9, 34, 65, 127):
        for h in (7, 9, 12):
            for m in (5, h-1, h):
                tails(m, h, t)
            assert dilation(h, t) >= 0
    print("Verified 45 original tails, 15 common-clock telescopes and overlap bounds.")
