"""Exact checks of reverse residues, pair phases and both finite bounds."""
from itertools import product
from math import comb


def step(x):
    if x & 1:
        return (3*x-1)//2
    return None if x % 8 else 9*x//8


def back(y, cost):
    path = ""
    while cost > 0:
        if y % 3 == 1:
            y = (2*y+1)//3
            cost -= 1
            path += 'A'
        elif y % 9 == 0:
            y = 8*y//9
            cost -= 2
            path += 'B'
        else:
            return None
    return path if cost == 0 else None


def residue(v, modulus):
    z = 0
    for ch in reversed(v):
        w, f, c = (2, 3, 1) if ch == 'A' else (8, 9, 0)
        z = (f*z-c)*pow(w, -1, modulus) % modulus
    return z


def words(d):
    if d == 0:
        yield ''
    if d >= 1:
        for u in words(d-1):
            yield 'A'+u
    if d >= 2:
        for u in words(d-2):
            yield 'B'+u


def reverse():
    tests = flips = 0
    for d in range(1, 11):
        mod = 3**d
        expect = {residue(v, mod): v for v in words(d)}
        actual = {t: back(t, d) for t in range(mod) if back(t, d) is not None}
        assert actual == expect
        for t, v in expect.items():
            tests += 1
            for i in range(len(v)-1):
                if v[i:i+2] == 'AB':
                    alt = v[:i]+'BA'+v[i+2:]
                    D = i+2*v[:i].count('B')
                    E = i+v[:i].count('B')
                    assert ((t-residue(alt, mod))*2**(D+4)-3**E) % mod == 0
                    flips += 1
    return tests, flips


def centered(x, mod):
    return (x+mod//2) % mod - mod//2


def records():
    checked = 0
    for pat, m in product(('AA', 'BB', 'AB', 'AAABBB', 'ABBAAA'), (4, 5)):
        r = 32*m
        rows = []
        D = i = 0
        while r > m:
            b = pat[i:i+2].count('B')
            w, f = 2**(2+2*b), 3**(2+b)
            s = 2**(D+4)
            rows.append((3**r, pow(s, -1, 3**r), w, f))
            D += 2+2*b
            r -= 2+b
            i = (i+2) % len(pat)
        seen = {}
        for h in range(3**m):
            end = centered(h*pow(2**(D+4), -1, 3**r), 3**r)
            nxt, ks = end, []
            for M, inv, w, f in reversed(rows):
                z = centered(h*inv, M)
                k, rem = divmod(w*nxt-z, M//f)
                assert rem == 0 and abs(k) <= 73
                if 146*abs(z) < M and 146*abs(nxt) < M//f:
                    assert k == 0
                ks.append(k)
                nxt = z
            key = tuple(ks)
            if key in seen:
                h0, b0 = seen[key]
                assert (h-h0-2**(D+4)*(end-b0)) % rows[0][0] == 0
                raise AssertionError("unexpected collision in sample")
            seen[key] = (h, end)
            checked += 1
    # A short block can fail reconstruction. The terminal numerator
    # difference really can be nonzero before imposing scale separation.
    found = False
    for r in range(4, 10):
        seen = {}
        for h in range(3**(r-1)):
            a = centered(h*pow(16, -1, 3**r), 3**r)
            b = centered(h*pow(64, -1, 3**(r-2)), 3**(r-2))
            k, rem = divmod(4*b-a, 3**(r-2))
            assert rem == 0
            if k in seen:
                h0, a0, b0 = seen[k]
                assert b != b0 and a-a0 == 4*(b-b0)
                assert (h-h0-64*(b-b0)) % 3**r == 0
                found = True
            seen[k] = (h, a, b)
    assert found
    return checked


def counts():
    checks = 0
    cut = [1]
    for d in range(1, 17):
        cut.append(cut[d-1]+cut[max(0, d-3)])
    for d, t in product(range(15), [0, 12345, 2**68+7]):
        live = [9+18*(i+t) for i in range(2**d)]
        for n in range(d+4):
            live = [z for x in live if (z := step(x)) is not None]
            for k in range((d-n)//2+1):
                lower = sum(comb(n,j)*4**(k-j) for j in range(min(n,k)+1))
                assert len(live) >= lower
            if n >= d:
                assert len(live) <= cut[d]
            checks += 1
    return checks


if __name__ == "__main__":
    print("Reverse words and exchanges:", reverse(), "phase records:", records(),
          "finite counts:", counts())
