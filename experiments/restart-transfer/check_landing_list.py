"""Integer checks for LandingList.md. No asymptotic estimates are inferred from samples."""
from fractions import Fraction as F


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def allowable(m, y, i, j, A):
    return y < m and (i <= j or 5**(i-j)*y**A <= 4**(i-j)*m**A)


def check():
    assert __debug__
    for m in range(2, 4096):
        x = m
        for i in range(151):
            if x == 1:
                assert allowable(m, 1, i, 0, 128)
                break
            x = step(x)
        else:
            raise AssertionError(m)

    a1, b1, a2, b2 = map(F, ['.878', '.995', '.505', '.575'])
    correction = F('1.002')
    assert (1+F(5, 12*4096))**11 < correction
    assert correction*3**6 < F(4, 5)*2**11
    assert correction*F(3, 2)**7 < 18
    powers = sorted(F(x, 1 << (x.bit_length()-1)) for x in (3**j for j in range(1, 8)))
    assert max(y/x for x, y in zip(powers, powers[1:]+[2*powers[0]])) == F(9, 8)
    for a, b, low, high in [(a1, b1, F(23, 20), 2), (a2, b2, 2, F(69, 20))]:
        assert b/a > F(9, 8)*correction
        assert F(1, 2) < a < b <= 1
        assert 1+F(1, 128) <= low*a <= high*b <= 2-F(1, 128)
        assert correction*3**7 < 256*18*a

    tight = F('1.005')
    assert (1 + F(5, 12*4096))**41 < tight
    assert tight*3**40 < F(4, 5)*2**65
    assert tight*F(3, 2)**41 < 2**24
    extended = sorted(F(x, 1 << (x.bit_length()-1)) for x in (3**j for j in range(1, 42)))
    gap = max(y/x for x, y in zip(extended, extended[1:]+[2*extended[0]]))
    assert gap == F(70368744177664, 68630377364883)
    assert gap*tight < min(F(94, 91), F(56, 53))
    assert tight*3**41 < 2**(42+24)*F('.53')

    # Exercise a superset of candidates, independent of the unknown failures.
    seen = set()
    checked = 0
    for m in range(4099, 2**16, 4):
        x, visits = m, []
        for i in range(1, 12):
            odd = x % 2
            x = step(x)
            if x*5 <= 4*m:
                break
            if odd:
                visits.append((i, x))
        else:
            assert len(visits) >= 7
            for H in [18*m, 19*m, 23*m, 29*m, (1 << 40) + 1]:
                for a, b in [(a1, b1), (a2, b2)]:
                    for j, (s, q) in enumerate(visits[:7], 1):
                        v, r = q, 0
                        while v < a*H:
                            v *= 2
                            r += 1
                        if v <= b*H:
                            assert v % 3 and s-r <= 7
                            for _ in range(r):
                                v = step(v)
                            assert v == q
                            checked += 1
                            seen.add(j)
                            break
                    else:
                        raise AssertionError((m, H, a, b))
    assert seen == set(range(1, 8))
    print('Seven-odd placement checks', checked)


if __name__ == '__main__':
    check()
