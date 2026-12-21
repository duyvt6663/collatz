"""Rotation return bounds and integer bridge examples for LandingPairs.md."""
from fractions import Fraction as F


def check_returns(a, b, limit):
    # Powers normalized into [1,2) represent the phases {d log2 3}.
    orbit = sorted(F(3**d, 1 << ((3**d).bit_length()-1))
                   for d in range(1, limit+1))
    assert all(v*a < u*b for u, v in zip(orbit, orbit[1:]+[2*orbit[0]]))


def check_bridges():
    count = 0
    for d in range(1, 42):
        p = 3**d
        for j in (p.bit_length()-1, p.bit_length()):
            assert d <= j <= 2*d
            modulus = 1 << j
            r = ((1 << d)*pow(p, -1, modulus)-1) % modulus
            for base in (1 << 100, 3**93):
                for h in range(36):
                    x = base + h
                    y = x + (r-x) % modulus
                    if y % 3 == 0:
                        y += modulus
                    assert y % 3 and x <= y < x+3*modulus <= x+6*p
                    w = y
                    for i in range(j):
                        assert w > 1 and w % 2 == (i < d)
                        w = (3*w+1)//2 if i < d else w//2
                    assert w % 3 and w*modulus == p*(y+1)-(1 << d)
                    assert 0 <= w*modulus-p*x < 4*p*modulus
                    count += 1
    return count


if __name__ == '__main__':
    for band in [(91, 94, 41), (53, 56, 41), (878, 995, 7), (505, 575, 7)]:
        check_returns(*band)
    assert F(89, 100)-F(89, 200) == F(89, 200)
    assert 8*F(1, 256) + 12*F(1, 1000) < F(1, 8)
    print('Four rotation covers and', check_bridges(), 'shortcut bridges checked')
