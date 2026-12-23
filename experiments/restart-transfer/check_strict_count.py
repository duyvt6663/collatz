"""Direct table, predecessor parsing, signed truncation and exact odd rows."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

code = run_path(str(Path(__file__).with_name('strict_score.py')))
step = code['step']
classify = code['classify']
gap = code['gap_mass']
ratio = code['ratio']
words = code['words']
signed = code['signed']


def table():
    assert (3*65536+1)**200 <= 2**317*65536**200
    assert 3**6309 < 2**10000
    assert 6309**6309 * 3691**3691 * 2**9500 > 10000**10000
    # delta > 1/20 and 200*10000 - 317*6309 = 47.
    assert 200*10000 - 317*6309 == 47
    delay = descent = 0
    keep = []
    for y in range(2, 65538):
        x = y
        j = 0
        while x >= y:
            j += 1
            x = step(x)
            assert j <= 135
        descent = max(descent, j)
        if y == 2:
            continue
        j, x, k, ok = 0, y, 0, True
        while x != 4:
            j += 1
            k += x & 1
            ok &= 10000*k > 6309*j
            x = step(x)
            assert j <= 1024
        delay = max(delay, j)
        if ok and y % 3:
            keep.append(y)
    assert keep == [4]
    return delay, descent


def assignment():
    total = exempt = 0
    for y in (4, 5, 7, 11, 17, 19, 65537, 65539):
        seen = set()
        for m, t, v in words(y, 28):
            assert (m, t, v) not in seen
            seen.add((m, t, v))
            assert t+m <= 28
            if m == 0:
                assert v == y and t == 0
                continue
            assert v & 1
            k = 0
            x = v
            for j in range(t):
                if x % 3:
                    # Incoming suffix from every unit date, including
                    # the even states between two odd departures.
                    assert (m-k)*10000 <= (t-j)*6309
                else:
                    assert j == 0
                k += x & 1
                x = step(x)
            assert x == y and k == m
            if t*6309 < 10000*m:
                exempt += 1
                assert v % 3 == 0
            total += 1
    # 3 -> 5 -> 8 -> 4. The last inverse drop is allowed only at 3.
    assert (2, 3, 3) in set(words(4, 5)) and exempt > 0
    return total, exempt


def kernel():
    tests = 0
    for n in range(1, 33):
        for i in range(n+3):
            for s in range(i, 2*n+3):
                assert ratio(n, i, s) == gap(n-i, 2*n-s)/gap(n, 2*n)
                tests += 1
    sources = signed(4, 36)
    mass = defaultdict(F)
    for l, t, v in words(4, 36):
        mass[l, t] += F(4, v)
    count = 0
    for m in range(19):
        for u in range(m, 37-m):
            term = sum(e*gap(m-l, u-t) for (l, t), e in sources.items()
                       if l <= m and t <= u)
            assert term == mass[m, u]
            count += 1
    for cap in (2, 5, 10, 19, 36):
        src = signed(4, cap)
        assert src == {k: v for k, v in sources.items() if sum(k) <= cap}
        for n in (8, 30, 401, 10**6):
            for s, i in ((0, 0), (8, 6), (34, 24), (101, 72)):
                response = sum(e*ratio(n, i+l, s+t) for (l, t), e in src.items())
                q = sum(e*(1-ratio(n, i+l, s+t)) for (l, t), e in src.items())
                assert response+q == sum(src.values())
    return tests, count


def layers():
    # Stop at one true inverse depth, retaining the specified time cap.
    # Re-expand each coefficient from all shorter signed sources.
    tests = 0
    for y, stop in ((4, 42), (7, 1)):
        state = classify(y, stop)
        assert state is not None
        s, i = state
        for m in (1, 2, 3):
            src = signed(y, 11*m)
            by_time = defaultdict(F)
            for l, t, v in words(y, 11*m):
                if l == m:
                    by_time[t] += F(y, v)
            for u in range(10*m+1):
                assert by_time[u] == sum(e*gap(m-l, u-t)
                                         for (l, t), e in src.items()
                                         if l <= m and t <= u)
                tests += 1
            for n in (5, 18, 80):
                q = sum(e*(1-ratio(n, i+m, s+t) if s >= 0 else 1)
                        for t, e in by_time.items())
                assert code['layer'](y, n, m, stop)[1] == q
    return tests


def odd_rows():
    sources = signed(4, 36)
    rows = 0
    # The linear multiplier alone gives the inclusive start bound.
    # No label y>=5 reaches 4 strictly within these dates, since
    # y*3^i > 4*2^s at all relevant (s,i).
    for s in range(1, 25):
        assert 5*3**(6309*s//10000+1) > 4*(1 << s)
    for n in range(1, 13):
        direct = F(0)
        for x in range(1, (4 << (2*n))//(3**n)+1, 2):
            v, k = x, 0
            for _ in range(2*n):
                k += v & 1
                v = step(v)
            if (v, k) == (4, n):
                direct += F(1, x)
                rows += 1
        inv = sum(F(1, x) for m, t, x in words(4, 3*n) if (m, t) == (n, 2*n))
        ans = sum(e*ratio(n, l, t) for (l, t), e in sources.items())/4
        assert direct == inv and direct/gap(n, 2*n) == ans
        if n == 12:
            assert direct == F(1, 105) and ans == F(8388608, 70984095)
            assert ans < F(1, 7)  # ln(4/3)/2 > 1/7 from atanh(1/7).
            assert code['scores'](4, n, 2, 1024)[1]/4 == F(-1, 184)
    # Three itself is excluded as a label, though it pays into 4.
    assert classify(3, 10) is None and classify(4, 10) == (0, 0)
    return rows


if __name__ == '__main__':
    print('Table max dates to 4 and to a drop', table())
    print('Inverse words and terminal exemptions', assignment())
    print('Binomial ratios and convolved cells', kernel())
    print('Single-layer cells', layers())
    print('Exact central row starts, n=1..12', odd_rows())
