"""Exact specializations and shifted congruences, plus conditional phase checks."""
from cmath import exp
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import cos, pi, prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name('check_phase_code.py')))
forward, centred = base['forward'], base['centred']


def evaluate(P, x):
    return sum(c*x**i for i, c in enumerate(P))


def numerator(terms):
    out = [1]
    for q, z, _ in terms:
        out = [q*(z*b+a) for a, b in zip([0]+out, out+[0])]
    return out


def polynomial(left, right):
    a = prod(t[2] for t in left)
    b = prod(t[2] for t in right)
    return [b*x-a*y for x, y in zip(numerator(left), numerator(right))]


def equal_sums(data, s, H, T):
    M = 1 << H
    for k, (q, z, v) in data.items():
        assert (pow(3, k, M)*q*(T+z)-v) % M == 0
    table = {}
    for ks in combinations_with_replacement(data, s):
        new = [data[k] for k in ks]
        old = table.setdefault(sum(ks), new)
        P = polynomial(new, old)
        assert evaluate(P, T) % M == 0
        if any(P):
            yield P


def specializations(stats):
    # Identically zero relations, then a nonzero family with common root 1/3.
    H = 100
    T = pow(3, -1, 1 << H)
    points = {i: (1, 0, 3**(i-1)) for i in range(1, 12)}
    assert not list(equal_sums(points, 3, H, T))
    points = {i: (2*i+1, (-1)**i*i, 3**(i-1)*(2*i+1)*(1+3*(-1)**i*i))
              for i in range(1, 12)}
    for s in (2, 3, 4):
        for P in equal_sums(points, s, H, T):
            assert sum(c*3**(s-i) for i, c in enumerate(P)) == 0
            stats['specializations at 1/3'] += 1
    # A genuine quadratic specialization. 2*(Y+1)*(Y+4)-(Y+5)^2 = Y^2-17.
    for H, T, indices in [(8, 233, (46, 51, 56)), (10, 745, (238, 211, 184)),
                          (14, 9961, (3054, 1619, 184)), (15, 9961, (7150, 5715, 4280))]:
        points = dict(zip(indices, ((5, 1, 2), (5, 5, 2), (5, 4, 1))))
        polys = list(equal_sums(points, 2, H, T))
        assert len(polys) == 1
        a, b, c = polys[0]
        assert c and b == 0 and a == -17*c
        assert (T*T-17) % (1 << H) == 0
        stats['quadratic cases'] += 1
    assert stats['specializations at 1/3']


def check(n, size, stats):
    M = 1 << n
    first = n-size
    groups = defaultdict(list)
    for x in range(M):
        bits = forward(n, x)[0]
        key = bits[:first], tuple(sum(bits[i:i+2]) for i in range(first, n, 2))
        groups[key].append((x, bits))
    for (prefix, counts), group in groups.items():
        start = sum(prefix)
        K = [start+sum(counts[:j]) for j in range(len(counts)+1)]
        choices = [list(range(1, 4)) if e == 1 else [3] for e in counts]
        # Each bit of mask 1,2,3 allows one orientation of a mixed pair.
        for q in (1, 3, 9, 17):
            inv = pow(q, -1, M)
            for v in range(1, 6):
                a = [centred(v*inv*pow(3, -k-1, M), 1 << (size-2*j))
                     for j, k in enumerate(K)]
                d = []
                for j, e in enumerate(counts):
                    value, rem = divmod(3**e*a[j+1]-a[j], 1 << (size-2*j-2))
                    assert rem == 0
                    d.append(value)
                for i in range(len(counts)):
                    H = size-2*i
                    mod = 1 << H
                    for l in range(i+1, len(counts)+1):
                        T = -sum((1 << (size-2*j-2))*d[j]*pow(3, K[j]-K[l], mod)
                                 for j in range(i, l)) % mod
                        assert (pow(3, K[l]+1, mod)*q*(a[l]+T)-v) % mod == 0
                        stats['shift identities'] += 1
                if v > 2 or q > 3:
                    continue
                for masks in product(*choices):
                    allowed = [x for x, w in group if all(
                        e != 1 or (masks[j] >> w[first+2*j]) & 1
                        for j, e in enumerate(counts))]
                    actual = sum(exp(2j*pi*((v*inv*x) % M)/M) for x in allowed)/len(group)
                    expected = prod((abs(cos(pi*a[j]/(1 << (size-2*j))))
                                     if masks[j] == 3 else 0.5)
                                    for j, e in enumerate(counts) if e == 1)
                    bound = prod(max(0.5, abs(cos(pi*a[j]/(1 << (size-2*j)))))
                                 for j, e in enumerate(counts) if e == 1)
                    assert abs(abs(actual)-expected) < 1e-11 and expected <= bound+1e-12
                    stats['conditional products'] += 1
        stats['revealed histories'] += 1


def progressions(n, stats):
    M = 1 << n
    for q in (1, 3, 5, 9, 17):
        inv = pow(q, -1, M)
        for c in range(q):
            for x in range(M):
                z = inv*(x-c) % M
                lo, hi = x//2, min(x+1+M//8, M)
                for u, w in ((lo, hi), (0, M), (0, lo), (hi, M)):
                    direct = u <= x < w and x % q == c
                    via = any(u <= q*y+c < w for y in (z, z-M))
                    assert direct == via
                    stats['progression tests'] += 1


if __name__ == '__main__':
    stats = Counter()
    specializations(stats)
    for n in range(5, 12):
        check(n, min(n//2*2, 8), stats)
        progressions(n, stats)
    print(dict(stats))
