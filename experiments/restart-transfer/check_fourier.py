"""Exact residue, exchange and reconstruction tests for Fourier.md."""
from itertools import product


def words(d):
    if d == 0:
        yield ""
    if d >= 1:
        for v in words(d - 1):
            yield 'A' + v
    if d >= 3:
        for v in words(d - 3):
            yield 'B' + v


def inverse(v, shift, step, modulus):
    z = 0
    for letter in reversed(v):
        w, f, c = (2, 3, 1) if letter == 'A' else (8, 9, 0)
        z = (w*z + c)*pow(f, -1, modulus) % modulus
    return (z - shift)*pow(step, -1, modulus) % modulus


def direct(x, d):
    v = ""
    while d > 0:
        if x % 2:
            x = (3*x - 1)//2
            v += 'A'
            d -= 1
        elif x % 8 == 0:
            x = 9*x//8
            v += 'B'
            d -= 3
        else:
            return None
    return v if d == 0 else None


def exchanges():
    checks = swaps = 0
    for d in range(1, 15):
        modulus = 1 << d
        for shift, step in [(1, 1), (9, 9), (17*modulus, -13)]:
            seen = set()
            for v in words(d):
                t = inverse(v, shift, step, modulus)
                assert t not in seen
                seen.add(t)
                assert direct(shift + step*t, d) == v
                checks += 1
                for i in range(len(v) - 1):
                    if v[i:i+2] != 'AB':
                        continue
                    u = v[:i] + 'BA' + v[i+2:]
                    twos = i + 2*v[:i].count('B')
                    threes = i + v[:i].count('B')
                    delta = (1 << twos)*pow(step*3**(threes+3), -1, modulus)
                    assert (t - inverse(u, shift, step, modulus) - delta) % modulus == 0
                    swaps += 1
            assert seen == {i for i in range(modulus) if direct(shift+step*i, d) is not None}
    return checks, swaps


def centred(a, modulus):
    return (a + modulus//2) % modulus - modulus//2


def records():
    # Test the single-block identities at small m. The asymptotic
    # entropy estimate in the proof requires much larger m.
    total = 0
    for m, step, pattern in product([7, 8], [1, 9, -13],
                                     ['AA', 'BB', 'AB', 'AABBAB', 'BBABABAA']):
        d = 32*m
        r = d
        i = 0
        M = 1
        rows = []
        while r > m:
            D = 1 << r
            inv = pow(step*27*M, -1, D)
            pair = pattern[i:i+2]
            w = 2**(2+2*pair.count('B'))
            f = 3**(2+pair.count('B'))
            r -= w.bit_length()-1
            M *= f
            i = (i+2) % len(pattern)
            rows.append((D, inv, w, f))
        assert M >= 1 << d
        mod = 1 << r
        inv_final = pow(step*27*M, -1, mod)
        codes = set()
        for h in range(1 << m):
            active = 0
            ks = []
            final = centred(h*inv_final, mod)
            nxt = final
            for D, inv, w, f in reversed(rows):
                b = centred(h*inv, D)
                active += 146*abs(b) >= D
                k, rem = divmod(f*nxt-b, D//w)
                assert rem == 0 and abs(k) <= 73
                if 146*abs(b) < D and 146*abs(nxt) < D//w:
                    assert k == 0
                ks.append(k)
                nxt = b
            assert sum(k != 0 for k in ks) <= 2*active+1
            assert tuple(ks) not in codes
            codes.add(tuple(ks))
            total += 1
    return total


if __name__ == '__main__':
    assert 3**52 > 2**81
    checked, swapped = exchanges()
    print('Fourier words', checked, 'exchanges', swapped, 'block records', records())
