"""Exact suffix and interval checks. The finite sample does not test a limiting law."""
from math import isqrt

BASE = 1 << 16


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def site(x):
    if x <= BASE:
        return True
    score = 0
    for _ in range(x.bit_length()-1):
        score += 10000*(x % 2)-6309
        if score <= 0:
            return False
        x = step(x)
    return True


def eligible(x):
    return x > BASE//2 and x % 3 and site(x)


def entry(y):
    x, r, f, score, lowest = y, 0, 1, 0, 0
    while not site(x):
        score += 10000*(x % 2)-6309
        lowest = min(lowest, score)
        if x % 2:
            f *= 3
        x = step(x)
        r += 1
        assert r < 4096
    # The last score is at most every preceding score, including zero.
    assert score == lowest
    assert 0 <= (x << r) - f*y <= 6499 << r
    return x, r, f


def check():
    assert (3*6499+1)**6309 < (6499**6309 << 10000)
    for width in range(19):
        assert 2**width <= 3**(6309*width//10000+1)
    kinds = [0, 0]
    for y in range(BASE+1, 4*BASE):
        v, r, _ = entry(y)
        assert v > BASE//2
        if r:
            kinds[int(v > BASE)] += 1
    assert min(kinds) > 0
    print('Later first sites, in table or above', kinds)
    labels = inner = outer = adjusted = baseline = low = 0
    d = 3**10
    for v in range(BASE//2+1, 2*BASE):
        if not eligible(v):
            continue
        labels += 1
        budget = 6500+isqrt(v)
        assert 4*budget < v
        x, scale, den = v, 1, 1
        while x > 1:
            assert den.bit_length() < 4096
            assert scale*v <= x*den
            low += int(2*den <= scale*v < 4*den and x >= 6)
            a = 2*d*den <= scale*(v-6499) and scale*v < 3*d*den
            b = 2*d*den <= scale*v < 3*d*den
            c = 2*d*den <= scale*v and scale*(v-budget) < 3*d*den
            e = 2*d*den <= scale*v < 4*d*den
            assert a <= b <= c <= e
            inner += a
            baseline += b
            adjusted += c
            outer += e
            if x % 2:
                scale *= 3
            den *= 2
            x = step(x)
    assert labels == 23260 and outer == 44060 and low == 0
    assert 0 < inner < baseline < adjusted < outer
    print('Sites, inner, narrow from site, adjusted, outer', labels, inner, baseline, adjusted, outer)


if __name__ == '__main__':
    check()
