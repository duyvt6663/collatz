"""Exact dyadic covering and finite ordinary orbit at the minimum ratio."""
from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name('check_minimum.py')))


def cylinder(word):
    b, P, W, k = 13, 27, 1, 0
    for a in word:
        w, f = (2, 3) if a == 'A' else (8, 9)
        j = ((a == 'A')-b)*pow(P, -1, w) % w
        b, P, W, k = (f*(b+P*j)-(a == 'A'))//w, f*P, w*W, k+W*j
    return b, P, W, k


def residues(r, k):
    # Undo A^(r-3) ending at 2 mod 8, then invert k choices of AAA or B.
    x, D = 2, 8
    for _ in range(r-3):
        D *= 2
        x = (2*x+1)*pow(3, -1, D) % D
    layer = [x]
    for _ in range(k):
        D *= 8
        a = 8*pow(27, -1, D) % D
        b = 8*pow(9, -1, D) % D
        layer = [j for y in layer for j in ((1+a*(y-1)) % D, (b*y) % D)]
    assert D == 2**r * 8**k
    assert len({x % 8**k for x in layer}) == len(layer) == 2**k
    return layer, D


def covering():
    # A direct net check at smaller k than the general sufficient bound.
    r, k = 14, 18
    layer, D = residues(r, k)
    multiplier = pow(27, -1, D)
    occupied = {((x*multiplier) % D)//8**k for x in layer}
    assert len(occupied) == 2**r
    print('Nonempty dyadic bins', len(occupied))


def orbit():
    prefix = core['SEED'][:197]
    r, k = 25, 17
    layer, D = residues(r, k)
    b, P, W, j = cylinder(prefix)
    multiplier = pow(P, -1, D)
    z, i = min((((x-b)*multiplier) % D, t) for t, x in enumerate(layer))
    assert z < 2*8**k
    blocks = ''.join('B' if i >> h & 1 else 'AAA' for h in range(k))
    word = prefix + blocks + 'A'*(r-3)
    u = 9+18*(W*z+j)
    X = x = (3*u-1)//2
    for t, a in enumerate(word):
        if t == len(prefix):
            assert x == b+P*z
        w, f = (2, 3) if a == 'A' else (8, 9)
        assert x % w == (a == 'A')
        x = (f*x-(a == 'A'))//w
    assert x % 8 == 2
    assert core['maximum'](word) == (2, 5, 2)
    widths, mult = core['products'](word)
    for d, t in [(0, 232), (6, 245)]:
        assert d == 0 or word[d-2:d] == 'BA'
        assert 27*widths[t] <= 12*mult[d]*(X-1) < 27*widths[t+1]
        assert 21*mult[d]*X < 27*widths[t+2]
        print('Offset', d, 'crossing', t, 'edges after both dates', len(word)-t-2)
    print('Legal rows', len(word), 'bits', u.bit_length(), 'u', u)


if __name__ == '__main__':
    assert __debug__
    covering()
    orbit()
