"""Exact small certificates for the multiscale neighbor test."""
from fractions import Fraction as F

M = 1 << 15


def mergers():
    # For an aligned block [M*b, M*(b+1)), equal pairs of these tags
    # give an exact merger, for every b. Eligibility depends on b mod 3.
    tags = []
    for r in range(M):
        x, h = r, 0
        for _ in range(15):
            if x % 2:
                h += 1
                x = 3*x+1
            x //= 2
        tags.append((h, x))
    worst = 0
    for b in range(3):
        last = {tag: r for r, tag in enumerate(tags) if (M*b+r) % 3}
        right = -1
        count = 0
        for i in range(M):
            if i and (M*b+i-1) % 3:
                right = max(right, last[tags[i-1]])
            if right < i+2:
                count += 1
                n = (72*i + M//2)//M
                worst = max(worst, abs(72*i-M*n), abs(72*(i+1)-M*n))
        print('block residue', b, 'uncovered unit cells', count)
    assert 25*worst < 2*M
    print('maximum scaled distance', worst, '/', M)


def ten_edges():
    # prev is indexed modulo 3^h for h-1 inverse gaps.
    prev = [None, 0, 0]
    maxima = []
    for h in range(1, 11):
        m = 3**h
        row = [None]*(3*m)
        for v in range(1, 3*m):
            if v % 3:
                row[v] = min(j + prev[((v << j)-1)//3 % m]
                             for j in range(1, 26) if (v << j) % 9 in (4, 7))
        maxima.append(max(c for c in row if c is not None))
        prev = row
    assert maxima[-1] <= 25
    print('maximum costs', maxima)


def check():
    assert __debug__
    mergers()
    ten_edges()
    assert 2**158 < 3**100 < 2**160
    assert (F(5, 2)-F('1.58')) + F(11, 160) < 1
    assert F('1.58')*F(79, 80)*F('.4') > F('.6')
    block = sum(F(3**i, 2**(i+1)) for i in range(10))
    assert 3**10 * 16 <= 2**20
    assert (block + 1)*16/15 < 100
    assert F(301, 2**20) <= F(1, 5)
    assert F(1+3*F(1, 5), 8) <= F(1, 5)
    assert F(1, 2**6) * (1-F(8, 5*4)) >= F(1, 2**8)
    assert F(9, 10)*F('.44') < F('.40')
    assert 2**18 * 2**8 < 16**8
    assert F(92, 100)**8 > F(1, 2)
    assert (1-F(8, 100*49))**800 < F(1, 2)


if __name__ == '__main__':
    check()
