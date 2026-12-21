"""Exact high-budget transition and finite checks of the reflected score test."""
from bisect import bisect_right
from collections import Counter
from itertools import product

LOW = 704007688862702915346962
HIGH = 867009359805755653987963
WIN = 121170404662665412828065
LAST = 203364080531851927314033


def path(y, n):
    """Include the initial B in the products but take n further rows from y."""
    assert y % 3 == 0 and y >= 3
    x = [y]
    m, w = 9, 8
    for _ in range(n):
        q = x[-1]
        if q % 2:
            m, w = 3*m, 2*w
            x.append((3*q-1)//2)
        else:
            assert q % 8 == 0
            m, w = 9*m, 8*w
            x.append(9*q//8)
    return x, m, w


def scores(values):
    out = [0]
    for x in values:
        out = [s+c*x for s in out for c in range(5)]
    return out


def transition():
    """The two possible inputs are certified separately by sieve_full.py."""
    Y = 3*2**76
    assert HIGH == (8*430304*(9*(Y//9+1)-1))//900000
    assert HIGH < 5*Y
    x, m, w = path(WIN, 107)
    k = WIN//3
    assert k % 3 and (2*sum(x)+5*k)*w <= LOW*m
    assert LOW == ((2*sum(x)+5*k)*w+m-1)//m and LOW < HIGH
    assert x[-1] % 8 in (2, 4, 6)
    for n, expected in enumerate((47398104, 23232849, 32539463, 16145519), 108):
        x, m, w = path(LAST, n)
        h = HIGH*m//w
        a = scores(x[-12:-6])
        b = sorted(scores(x[-6:]))
        count = sum(bisect_right(b, h-v) for v in a)
        assert count == expected and count < 5**11
        print('Rows, terminal hits, target', n+1, count, 5**11)
    assert x[-1] % 8 in (2, 4, 6)


def small_words():
    """Every row word of lengths 1 through 5 and each class of k modulo 3."""
    checked = 0
    for n in range(5):
        for rows in product('AB', repeat=n):
            r, d = 0, 1
            for row in reversed(rows):
                f, w, c = (3, 2, 1) if row == 'A' else (9, 8, 0)
                d *= w
                r = (w*r+c)*pow(f, -1, d) % d
            k0 = (r*pow(3, -1, d)) % d or d
            for j in range(3):
                k = k0+d*j
                x, _, _ = path(3*k, n)
                tail = scores(x)
                assert all((v % 2 == 1) == (a == 'A') for a, v in zip(rows, x))
                z = [8*k]+[3*v for v in x]
                scaled = scores(z)
                exact = sorted(s//3 for s in scaled if s and s % 3 == 0)
                h = exact[5**(n+1)-1]
                assert h <= 2*sum(x)+5*k
                if k % 3:
                    center = 2*sum(x)+4*k
                    assert h == center + min(abs(t-center) for t in tail)
                for limit in (h-1, h):
                    t = 3*(15*(n+2)+54)*limit+1
                    q = 4*t
                    rlist = [v*pow(3, -1, q) % q for v in z]
                    assert all((f*rlist[i]-w*rlist[i+1]-c) % q == 0
                               for i, a in enumerate(('B',)+rows)
                               for f, w, c in [(3, 2, 1) if a == 'A' else (9, 8, 0)])
                    hits = Counter(v % q for v in scores(rlist) if 0 < v % q <= limit)
                    assert hits == Counter(v for v in exact if v <= limit)
                    assert (sum(hits.values()) >= 5**(n+1)) == (limit == h)
                    checked += 1
    print('Small exact and modular comparisons', checked)


if __name__ == '__main__':
    assert __debug__
    small_words()
    transition()
