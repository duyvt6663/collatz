"""Check constants, genuine neighbor triples and parity offsets for FiniteNeighbors.md."""
from fractions import Fraction as F


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def check():
    p = F('.24')
    alpha = F('1.5849')
    assert 2**alpha.numerator < 3**alpha.denominator < 2**(2*alpha.denominator)
    # 2^(25 H(6/25)) < 2^20.
    assert 25**25 < (2**20)*(6**6)*(19**19)
    assert F('.217') + F('.2929')*F('1.99') == F('.799871') < F('.8')
    for us, count, fast, gap, target in [
            ('.557', '.4456557', '1.57371', '.891700132', '.89'),
            ('.625', '.5000625', '1.64375', '.8070725', '.80')]:
        u = F(us)
        assert alpha*(1-u+p*u) > u
        assert F('.8001')*u == F(count) > F('.445')
        assert 1+F('1.03')*u == F(fast)
        assert F('2.47') - F(fast) > F(target)
        assert alpha*(1-u+p*u)-F('.04')*u == F(gap) > F(target)
    rows = [(3, 5, -2, 2, -3, 3, 1, 4), (3, 5, 1, 1, -2, 1, 0, 2),
            (7, 1, -1, 1, -65, 25, 12, 14), (7, 1, 2, 2, -30, 8, 2, 8)]
    total = 0
    for r, rem, e, j, c, t, odds, loss in rows:
        h, a = 0, c
        for _ in range(t):
            h += a%2
            a = step(a)
        assert a == -1 and h == odds and j+t-h == loss
        for k in range(30+rem, 90+rem, 6):
            for m in range(535, 535+200*576, 576):
                y, rest = divmod((m << k)-(1 << r), 3)
                assert not rest and y%3 and y%(1 << (r+1)) == 1 << r
                w = y + e
                assert w%3 and all(v%3 == 0 for v in range(min(w, y)+1, max(w, y)))
                for i in range(k):
                    if i == j:
                        assert w == (m << (k-j)) + c
                    assert w > 1 and y > 1
                    w, y = step(w), step(y)
                assert y == m and w == 3**(k-loss)*m-1
                total += 1
    for d in range(1, 14):
        for sign in [-1, 1]:
            scale = 3**(d+3)
            seen = set()
            for m in range(1, 2**d+1):
                s = scale*m + sign
                w, h, bits = s, 0, 0
                for _ in range(d):
                    bits = 2*bits+w%2
                    h += w%2
                    w = step(w)
                assert 0 <= (w << d)-s*3**h < (3**h << d)
                assert bits not in seen
                seen.add(bits)
    print(total, 'neighbor paths and both signs through 13 parity bits checked')


if __name__ == '__main__':
    check()
