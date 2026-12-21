"""Congruence, clocks, residue tests and two independent counters for AgedLoss."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path

code = run_path(str(Path(__file__).with_name('strict_score.py')))
decode = code['decode']
step = code['step']


@lru_cache(maxsize=None)
def H(i, upper):
    return (3**i).bit_length()-1 + (i > 0 and upper)


def words(j, upper):
    def recurse(prefix):
        if len(prefix) == j:
            yield prefix
            return
        v = prefix[-1] if prefix else 0
        for t in range(v+1, H(len(prefix)+1, upper)+1):
            yield from recurse(prefix+(t,))
    yield from recurse(())


def seed(prefix):
    parities = []
    h = 0
    for u in prefix:
        parities.extend([1]+[0]*(u-h-1))
        h = u
    x0 = decode(parities+[1])-(2 << h)
    v = x0
    for _ in range(h):
        v = step(v)
    assert 0 < x0 < (2 << h) and v % 2
    return x0, (3*v+1)//2


def direct(j, upper, k):
    census = {}
    for x in range(3, 2 << H(j, upper), 2):
        v = x
        t = 0
        path = []
        lost = False
        for i in range(1, j+2):
            w = 3*v+1
            g = (w & -w).bit_length()-1
            v, t = w >> g, t+g
            valid = t <= H(i, upper) if upper else v >= x
            if i == j+1:
                lost = not valid
                break
            if not valid:
                break
            path.append(t)
        if len(path) != j or x >= 2 << path[-1]:
            continue
        b = x.bit_length()-1
        r = next(i+1 for i, u in enumerate(path) if b <= u)
        if r > k:
            census[x] = (tuple(path), j-r, lost)
    return census


def residues(s, Q):
    M = 1 << Q
    return -sum((1 << (a-1))*pow(3, -i, M) for i, a in enumerate(s, 1)) % M


def congruence(j, upper, k):
    census = {}
    seeds = {}
    seen = set()
    sets = defaultdict(set)
    for w in words(j, upper):
        prefix = w[:k]
        if prefix not in seeds:
            seeds[prefix] = seed(prefix)
        x0, c = seeds[prefix]
        T = prefix[-1]
        g = 3**(k+1)
        s = tuple(u-T for u in w[k:])
        Q = H(j+1, upper)-T
        M = 1 << Q
        e = residues(s, Q)
        assert (prefix, e) not in seen
        seen.add((prefix, e))
        sets[T, Q].add(e)
        z = (e-c)*pow(g, -1, M) % M
        z0 = z % (1 << s[-1])
        if z0 == 0:
            continue
        x = x0 + (z0 << (T+1))
        b = x.bit_length()-1
        r = next(i+1 for i, t in enumerate(w) if t >= b)
        d = b-T
        assert k < r and w[r-2] < b
        assert 1 << (d-1) <= z0 < 1 << d
        for q in (1, 3, 5, 9, 25):
            assert (x-x0)*pow(2, -T-1, q) % q == z0 % q
        assert x not in census
        census[x] = (w, j-r, z0 == z)
    return census, sets


def compare(j, upper, k):
    a = direct(j, upper, k)
    b, sets = congruence(j, upper, k)
    assert a == b
    return len(a), sum(t[-1] for t in a.values()), sets


def payment(j, r, k, upper):
    # B and C after removing their common factor ln(2)/2.
    present, lost, later = Counter(), Counter(), Counter()
    for n in (j, j+1):
        for w in words(n, upper):
            v = w[r-1]-(w[r-2] if r > 1 else 0)
            p = w[:k]
            if n == j:
                present[p] += F(v, 1 << w[-1])
                lost[p] += F(v, 1 << H(j+1, upper))
            else:
                later[p] += F(v, 1 << w[-1])
    assert present == later + lost
    return len(present)

def frequencies(sets):
    tests = cases = points = 0
    for (_, Q), E in sets.items():
        M = 1 << Q
        assert len(E) <= M
        if Q >= 3:
            assert pow(3, M//4, M) == 1
            assert pow(3, M//8, M) != 1
        for h in range(1, M):
            # The second moment counts pairs with h(u-v)=0 modulo M.
            C = Counter(h*u % M for u in E)
            assert sum(v*v for v in C.values()) <= len(E)*gcd(h, M)
            tests += 1
        # Compare all lifted congruence classes against an independent scan
        # of the small modular progression, including arbitrary shifts.
        for q in (1, 3, 5, 9):
            if Q > 8:
                continue
            for g in (3, 27):
                for c in range(0, M, 5):
                    seen = Counter()
                    for u in E:
                        z = (u-c)*pow(g, -1, M) % M
                        if 1 <= z < M:
                            seen[z.bit_length(), z % q] += 1
                    true = Counter((z.bit_length(), z % q) for z in range(1, M)
                                   if (g*z+c) % M in E)
                    assert seen == true
                    cases += 1
                    points += M-1
    return tests, cases, points


def log_box(x):
    # Bound ln(x) by a positive series with a geometric remainder.
    assert 1 < x <= 3
    u = (x-1)/(x+1)
    lo = sum(2*u**a/a for a in range(1, 53, 2))
    return lo, lo+2*u**53/53/(1-u*u)


def constants():
    a, b = log_box(F(2))
    l, u = log_box(F(3))
    low, high = F(1584962500, 10**9), F(1584962501, 10**9)
    assert low < l/b <= u/a < high
    s = log_box(high/(high-1))[0]/b
    mass = log_box(low)[0]/b+(low-1)*s
    h, cost = mass/high, high-mass
    assert (s-1)/16-cost/4 > F(75, 10000)
    assert h/2-high/4-F(1, 16)-F(1, 256)-F(1, 512) > F(1, 100)
    assert h/2/(high+cost/(s-1)) > F(26895, 100000)


def aged_example():
    x = 27
    v = x
    t = j = r = 0
    while v >= x:
        w = 3*v+1
        a = (w & -w).bit_length()-1
        v, t, j = w >> a, t+a, j+1
        if not r and x < (2 << t):
            r = j
        assert j <= 40
    assert (r, j-1, j-1-r, t, v) == (3, 36, 33, 59, 23)


if __name__ == '__main__':
    count = loss = hist = checks = queries = points = 0
    for j in range(5, 11):
        for upper in (False, True):
            k = j-4
            n, l, data = compare(j, upper, k)
            count += n
            loss += l
            for e in range(4):
                hist += payment(j, j-e, k, upper)
            x, y, z = frequencies(data)
            checks += x
            queries += y
            points += z
    constants()
    aged_example()
    print('Compared entries / losses / prefix identities', count, loss, hist)
    print('Pairs by frequency / progression queries / points', checks, queries, points)
