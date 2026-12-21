"""Check exact-date margins, the entire residue adjustment and sample paths."""
from fractions import Fraction as F


def check_margins():
    beta, h = F('.8001'), F(1, 20000)
    assert beta*(1-h) == F('.800059995') > F(4, 5)
    assert F('3.17')/(1-h) < F('3.2')
    assert F('.217') + F('.2929')*F('2.03') + F('.783')*h == F('.81162615')
    for lo, hi, left, right in [
            (F(9, 8), 2, F('.91'), F('.94')),
            (2, F(27, 8), F('.53'), F('.56'))]:
        assert F('1.02') <= lo*left <= hi*right <= F('1.98')
    assert F(2, 3) + F('.02')/F('.75')*F(5, 3) < F(3, 4)
    assert 2**158 < 3**100
    for c in [F('2.03'), F('3.20')]:
        assert c - F(11, 5)*(c-1)/F('1.58') > 0


def check_lift():
    indices = {pow(2, e, 729): e for e in range(6, 492)}
    assert len(indices) == 486 and pow(2, 486, 729) == 1
    units = [w for w in range(1, 1458, 2) if w % 3]
    seen = set()
    for a in range(492, 492+486):
        for w in units:
            y = w << a
            e = indices[(y-381) % 729]
            u, r = divmod((w << (a-e))-1, 3)
            z, s = divmod(y-(1 << e)-57, 81)
            assert r == s == 0 and z % 576 == 535 and u % 2 == 1
            assert 27*z+19 == u << e and 3*u+1 == w << (a-e)
            if e not in seen:
                seen.add(e)
                x, odds = z, 0
                for _ in range(a):
                    odds += x % 2
                    x = (3*x+1)//2 if x % 2 else x//2
                assert (x, odds) == (w, 4)
    assert seen == set(range(6, 492))
    print(len(units)*486, 'residue pairs and', len(seen), 'full shortcut paths checked')


def check_labels():
    for h in range(5, 512):
        for v in range(h//2+1, h+1):
            if v % 3 == 0:
                continue
            choices = [j for j in range(3, 9) if (v << j) % 9 in (4, 7)]
            assert len(choices) == 2
            for j in choices:
                x = ((v << j)-1)//3
                assert x % 2 and x % 3
                for i in range(j):
                    assert x > h and x % 2 == int(i == 0)
                    x = (3*x+1)//2 if x % 2 else x//2
                assert x == v


if __name__ == '__main__':
    check_margins()
    check_lift()
    check_labels()
