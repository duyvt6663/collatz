"""Finite checks of the translated-prefix argument. No limiting estimate."""
from collections import Counter
from itertools import groupby


def trajectory(y, m):
    xs, ks, offsets = [y], [0], [0]
    for i in range(m):
        bit = xs[-1] % 2
        xs.append((3**bit * xs[-1] + bit) // 2)
        ks.append(ks[-1] + bit)
        offsets.append(3**bit * offsets[-1] + (bit << i))
        assert xs[-1] << (i + 1) == 3**ks[-1] * y + offsets[-1]
    return xs, ks, offsets


def valuation(z):
    assert z
    return (abs(z) & -abs(z)).bit_length() - 1


def verify_period(m, h, stats):
    size = 1 << m
    words, translated, choice = set(), set(), {}
    total = ptotal = 0
    forced = {}
    # Use the rational tilt .63 to test the geometric identity exactly.
    for y in range(size, 2*size):
        a, k, f = trajectory(y, m)
        b, j, g = trajectory(y+h, m)
        aa, kk, _ = trajectory(y+size, m)
        bb, jj, _ = trajectory(y+h+size, m)
        assert (k, j) == (kk, jj)
        assert aa[m]-a[m] == 3**k[m] and bb[m]-b[m] == 3**j[m]
        live = k[m] != j[m] or f[m] != g[m] + h*3**j[m]
        assert live == (a[m] != b[m] or aa[m] != bb[m])
        bits = tuple(x % 2 for x in a[:m])
        other = tuple(x % 2 for x in b[:m])
        words.add(bits)
        translated.add(other)
        mismatches, q = 0, 1
        for i, (u, v) in enumerate(zip(bits, other)):
            assert choice.setdefault(bits[:i], u != v) == (u != v)
            mismatches += u != v
            q *= 50 if u != v else (63 if u else 37)
        p = 63**k[m]*37**(m-k[m])
        pp = 63**j[m]*37**(m-j[m])
        assert p*pp*50**(2*mismatches) == q*q*(63*37)**mismatches
        total += q
        ptotal += p
        i = 0
        for agrees, stream in groupby(u == v for u, v in zip(bits, other)):
            length = sum(1 for _ in stream)
            if agrees:
                assert (b[i]-a[i]) % (1 << length) == 0
                if k[i] != j[i]:
                    val = valuation(3**k[i] - 3**j[i])
                    assert val <= 2 + (m.bit_length()-1)
                    width = max(0, length-val)
                    if width:
                        key = i, y % (1 << i), length
                        z = (y >> i) % (1 << width)
                        assert forced.setdefault(key, z) == z
                        stats['forced low bits'] += width
                elif live:
                    assert b[i] != a[i] and length <= valuation(b[i]-a[i])
                    stats['equal count live runs'] += 1
            i += length
        stats['words'] += 1
        stats['live'] += live
    assert len(words) == len(translated) == size
    assert total == ptotal == 100**m


def meetings(stats):
    # At an actual merger, small enough offsets force equal odd counts.
    for b in range(3, 11):
        for y in range(1 << b, 2 << b):
            xs, ks, fs = trajectory(y, 2*b)
            for h in (1, 2, 3, 7, 19):
                if y+h >= 2 << b:
                    continue
                ys, js, gs = trajectory(y+h, 2*b)
                for n in range(1, 2*b+1):
                    if xs[n] == ys[n]:
                        stats['first meetings'] += 1
                        if fs[n] < (1 << b)*3**ks[n] and gs[n] < (1 << b)*3**js[n]:
                            assert ks[n] == js[n]
                            assert fs[n]-gs[n] == h*3**ks[n]
                            stats['short offsets'] += 1
                        break


if __name__ == "__main__":
    counts = Counter()
    for m in range(1, 12):
        for h in sorted({1, 2, 5, 13, 2**(m//2), 2**m+1}):
            verify_period(m, h, counts)
    meetings(counts)
    assert 0 < counts['live'] < counts['words']
    assert counts['forced low bits'] and counts['equal count live runs']
    assert counts['short offsets']
    print(dict(counts))
