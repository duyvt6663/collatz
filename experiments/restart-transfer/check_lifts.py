"""Arithmetic and time checks for the common shift to 535 mod 576."""
from collections import Counter
from functools import lru_cache

G = 500
U = {pow(2, i, 729): i for i in range(6, 492)}
assert len(U) == 486 and set(U) == {i for i in range(729) if i % 3}


def shortcut(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def valuation(x):
    return (x & -x).bit_length()-1


@lru_cache(None)
def lift(x):
    b = valuation(x)
    r = x >> b
    rhs = (3*x+(1 << b)) << G
    i = U[(rhs-381)*pow(2, -b, 729) % 729]
    e, f = b+i, G+1-i
    z, rem = divmod(rhs-(1 << e)-57, 81)
    assert not rem and z % 576 == 535
    assert z*20 < x << G < 27*z
    W = shortcut(r)
    u, rem = divmod((W << f)-1, 3)
    assert not rem and u % 2 and 27*z+19 == u << e
    assert 3*u+1 == W << f and valuation(81*z+57) == e
    assert ((81*z+57+(1 << e)) >> G)-(1 << b) == 3*x
    return z


def direct(x):
    b = valuation(x)
    y, w = lift(x), x
    for _ in range(G):
        y = shortcut(y)
    for t in range(1, b+40):
        y, w = shortcut(y), shortcut(w)
        if t > b:
            assert y == w


def main():
    test = list(range(1, 12001))+[r << b for b in (143, 486, 1100)
                                   for r in range(1, 55, 2)]
    counts = Counter()
    offsets = {}
    for x in test:
        if x <= 729 or x > 12000:
            direct(x)
        y = 3*x+2
        a, b = lift(x), lift(y)
        c = b-3*a
        assert c % 576 == 82
        key = valuation(x), valuation(y), x % 729
        assert offsets.setdefault(key, c) == c
        counts[a] += 1
    assert max(counts.values()) <= 486
    print('Lift inputs', len(test), 'distinct', len(counts), 'max multiplicity',
          max(counts.values()), 'offset cases', len(offsets))


if __name__ == '__main__':
    main()
