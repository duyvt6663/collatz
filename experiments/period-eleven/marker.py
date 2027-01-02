"""Finite checks for the four-even marker. Run with python3 -I -B marker.py."""
from fractions import Fraction as Q


def valuation(x):
    assert x and x.denominator % 2
    a = abs(x.numerator)
    return (a & -a).bit_length() - 1


def signatures():
    """Recover every possible low even position from the preceding residual."""
    hits = []
    tests = largest_position = largest_last = 0
    for delta in range(18):
        for k in range(1, 3*(delta+2)+1):
            tests += 1
            residual = Q(5, 9)
            indices = []
            for i in range(1, k+1):
                if not residual:
                    break
                b = valuation(residual)
                largest_position = max(largest_position, b)
                indices.append(b)
                residual -= 2**b * Q(3)**(delta-k+i-b)
            if residual:
                largest_last = max(largest_last, valuation(residual))
            elif len(indices) == k:
                hits.append((delta, k, indices))
    assert hits == [(0, 3, [0, 2, 3]), (0, 4, [0, 1, 2, 3])]
    assert (tests, largest_position, largest_last) == (567, 108, 113)
    return tests, largest_position, largest_last, hits


def constants():
    """Every m-dependent comparison below is geometric or affine from m=42."""
    assert 2**5849 < Q(3, 2)**10000
    assert 2**585 > Q(3, 2)**1000
    assert 2**485 < Q(7, 5)**1000
    low, high = Q(5849, 10000), Q(585, 1000)
    assert Q(547, 10)*high < 32
    assert Q(5472, 100)*low > 32 and 42*low > 24
    assert 54*high < 32 - Q(1, 42)
    m = 42
    s = 3*m+12
    assert 3*2**(m+18)*Q(2, 3)**s < Q(1, 36)
    assert 2*Q(2, 3)**3 < 1
    assert 17*3**17*Q(2, 3)**s < Q(1, 36)
    assert 3*Q(2, 3)**6 < Q(1, 2) and 3*Q(2, 3)**3 < 1
    assert Q(485, 1000)*(51-Q(30, m)) > 23
    assert Q(485, 1000)*(Q(517, 10)-Q(30, m)) > Q(49, 2)
    assert 54*low-high*(3+Q(12, m))-Q(2, m) > 29
    # Upper bound K <= 54.72 m + 42. Square or raise to 50 to clear powers.
    b = Q(25, 21)
    c = Q(5, 8)
    slope50 = 2**50 * b**2736 * c**1225
    assert slope50 < 1
    assert (5 * 4**25 * b**42 * 2**10)**50 * slope50**m < 1
    assert 3**5 < 2**8
    assert 96*256*8 < 5*(199*256-100)
    # Exercise the centered numerator formula independently on mixed words.
    for length in range(1, 10):
        for mask in range(1 << length):
            positions = [j for j in range(length) if not ((mask >> j) & 1)]
            numerator = 0
            for j in range(length):
                numerator = (3*numerator if ((mask >> j) & 1)
                             else numerator + 2**j)
            assert numerator <= 3**(length-1)
            assert numerator == sum(2**j * 3**(length-j-1-len(positions)+i)
                                    for i, j in enumerate(positions, 1))


if __name__ == '__main__':
    assert __debug__
    print('signature checks', signatures())
    constants()
    print('all rational bounds and centered-word checks passed')
