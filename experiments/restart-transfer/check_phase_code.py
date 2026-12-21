"""Checks for ParityExtension, including adverse powers and full conditional fibres."""
from cmath import exp
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import cos, gcd, pi, prod
from pathlib import Path
from runpy import run_path

log_box = run_path(str(Path(__file__).with_name('check_aged_loss.py')))['log_box']


def constants():
    a, b = log_box(F(2))
    l, u = log_box(F(3))
    lower, upper = F(1584962500, 10**9), F(1584962501, 10**9)
    assert lower < l/b <= u/a < upper
    # alpha H(1/alpha) = log(alpha) + (alpha-1) log(alpha/(alpha-1)).
    low = log_box(lower)[0]/b + (lower-1)*log_box(upper/(upper-1))[0]/b
    high = log_box(upper)[1]/a + (upper-1)*log_box(lower/(lower-1))[1]/a
    assert F(94995552, 10**8) < low/upper <= high/lower < F(94995553, 10**8)
    delta = 1-high/lower
    assert 64*delta > 3 and delta-F(1, 256) > F(1, 25)
    assert (upper-low) < F(8, 100)
    assert (F(3, 2)**8/32)**25 < F(1, 256)


def forward(n, x, sign=1):
    bits = []
    for _ in range(n):
        bits.append(x % 2)
        x = (3*x+sign)//2 if x % 2 else x//2
    return tuple(bits), x


def inverse(bits):
    n = len(bits)
    return -sum((1 << i)*pow(3, -j, 1 << n)
                for j, i in enumerate((i for i, b in enumerate(bits) if b), 1)) % (1 << n)


def centred(x, mod):
    return (x+mod//2) % mod-mod//2


def fibres(n):
    out = defaultdict(list)
    for x in range(1 << n):
        bits, y = forward(n, x)
        assert inverse(bits) == x
        k = sum(bits)
        assert (1 << (n+k))*(y+1) <= 3**k*((x << k)+(1 << n))
        assert inverse(forward(n, x, -1)[0]) == -x % (1 << n)
        data = (sum(bits[:n % 2]),) + tuple(sum(bits[i:i+2]) for i in range(n % 2, n, 2))
        out[data].append(x)
    assert len(out) == (1 << (n % 2))*3**(n//2)
    return out


def check_codes(n, L, stats):
    # Test the compensated product at a rational bias. Character comparisons
    # use floating point and all shifts are separately checked as integers.
    p = 5/8
    theta = 1-2*p*(1-p)*(1-cos(pi/16))
    compensated = Counter()
    mesh, V = 1 << n, 1 << L
    for data, xs in fibres(n).items():
        k = sum(data)
        weight = len(xs)*p**k*(1-p)**(n-k)
        counts = list(data[1:])
        assert len(xs) == 1 << counts.count(1)
        bits = [data[0]] if n % 2 else []
        for e in counts:
            bits.extend((int(e > 0), int(e > 1)))
        x0 = inverse(bits)
        boundaries = list(range(n % 2, n+1, 2))
        K = [1+sum(bits[:i]) for i in boundaries]
        mods = [1 << (n-i) for i in boundaries]
        tables = defaultdict(dict)
        for v in range(1, V+1):
            a = [centred(v*pow(3, -k0, M), M) for k0, M in zip(K, mods)]
            mark = [16*abs(ai) >= M for ai, M in zip(a, mods)]
            assert a[-1] == 0 and not mark[-1]
            d = []
            factors = []
            reconstructed = [v*x0 % mesh]
            for j, e in enumerate(counts):
                di, rem = divmod(3**e*a[j+1]-a[j], mods[j+1])
                assert rem == 0 and abs(di) <= 7
                assert not di or mark[j] or mark[j+1]
                d.append(di)
                if e == 1:
                    shift = a[j] << boundaries[j]
                    reconstructed += [(x-shift) % mesh for x in reconstructed]
                    factors.append(abs(cos(pi*a[j]/mods[j])))
            assert sum(t != 0 for t in d) <= 2*sum(mark)
            assert sorted(reconstructed) == sorted(v*x % mesh for x in xs)
            stats['residue comparisons'] += len(xs)
            char = sum(exp(2j*pi*((v*x) % mesh)/mesh) for x in xs)/len(xs)
            assert abs(abs(char)-prod(factors)) < 2e-12
            compensated[v] += weight*prod(factors)/theta**sum(mark)
            stats['conditional products'] += 1
            for i in range(len(counts)):
                if mods[i] <= V:
                    continue
                for j in range(i+1, len(counts)+1):
                    label = tuple(d[i:j])
                    table = tables[i, j]
                    stats['block tests'] += 1
                    if label in table:
                        w, y, z = table[label]
                        assert a[i]-y == 3**(K[j]-K[i])*(a[j]-z)
                        assert 0 < abs(a[j]-z) <= mods[j] and 0 < v-w <= V
                        assert (3**K[j]*(a[j]-z)-(v-w)) % mods[i] == 0
                        stats['short fractions forced'] += 1
                    else:
                        table[label] = (v, a[i], a[j])
        for (i, j), table in tables.items():
            has_short = any(0 < abs(centred(3**K[j]*z, mods[i])) <= V
                            for z in range(1, mods[j]+1))
            if not has_short:
                assert len(table) == V
                stats['injective blocks without short fractions'] += 1
    assert all(t <= 1+1e-11 for t in compensated.values())


def fractions(H, L, h, s, cap, stats):
    # List all signed fractions for these small parameters. Use a
    # single choice at each exponent, as in the product argument.
    assert H >= s*(L+h+2)+L+3 and cap < 1 << (H-L-2)
    M = 1 << H
    g = 1
    chosen = {}
    for k in range(cap+1):
        for z in range(1, (1 << h)+1):
            v = centred(g*z, M)
            if 0 < abs(v) <= 1 << L:
                w = F(v, z)
                a, b = w.numerator, w.denominator
                assert a % 2 == b % 2 == 1 and (a-b*g) % (M >> L) == 0
                chosen.setdefault(k, w)
                stats['fraction witnesses'] += 1
        g = 3*g % M
    assert len(set(chosen.values())) == len(chosen)
    seen = {}
    for ks in product(chosen, repeat=s):
        w = prod(chosen[k] for k in ks)
        assert seen.setdefault(sum(ks), w) == w
        stats['ordered products'] += 1
        parts = [chosen[k] for k in ks]
        if all(gcd(a.numerator, b.denominator) == 1 for a in parts for b in parts):
            assert w.numerator == prod(a.numerator for a in parts)
            assert w.denominator == prod(a.denominator for a in parts)


if __name__ == '__main__':
    constants()
    stats = Counter()
    for n in range(5, 13):
        check_codes(n, min(4, n-2), stats)
    for params in [(14, 1, 2, 2, 256), (20, 2, 3, 2, 1024),
                   (24, 3, 4, 2, 12000), (27, 3, 2, 3, 40000)]:
        fractions(*params, stats)
    assert stats['short fractions forced'] and stats['injective blocks without short fractions']
    assert forward(3, 5, -1) == ((1, 1, 0), 5)
    print(dict(stats))
