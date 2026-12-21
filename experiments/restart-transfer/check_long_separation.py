"""Exact finite checks for LongSeparation.md. No asymptotic estimates are inferred."""
from math import comb


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def v2(x):
    return (x & -x).bit_length()-1


def clocks():
    for k in range(1, 513):
        m = 3**k
        v = v2(m-1)
        assert v <= 2+v2(k)
        for c in range(-256, 257):
            if c % 2 and k % 2 == 0:
                a, b = (3*c+1)//2, (c-m//3)//2
                assert (a-b) % 2
            if c % 2 == 0:
                a, b = c//2, (3*c+1-m)//2
                if c and v2(c) < v:
                    assert a and b and v2(a) == v2(b) == v2(c)-1
                else:
                    assert (bool(a and v2(a) == v-1)
                            != bool(b and v2(b) == v-1))
    for j in range(1, 14):
        q = 2**j
        g = [r*(q-r) for r in range(q)]
        for r in range(q):
            assert abs(g[r]-g[r-1]) <= q
            assert g[r-1]+g[(r+1)%q]-2*g[r] == 2*(q*(r == 0)-1)
    row = {1: 1}
    for i in range(1, 129):
        row = {j: row.get(j-1, 0)+row.get(j+1, 0) for j in range(1, i+2)}
        for z in range(1+i%2, i+2, 2):
            h = (i+z-1)//2
            assert row[z] == comb(i, h)-comb(i, h+1)


def check_pair_words(s=16):
    count = 0
    for residue in (0, 2):
        seen = set()
        for r in range(residue, 2**s, 4):
            x = r + 2**s * (1 + ((2-r)*pow(2**s, -1, 3)-1) % 3)
            assert x % 3 == 2
            a, b = (x, x+2) if residue == 2 else (x+2, x)
            u, v = a+3*2**s, b+3*2**s
            code = h = k = 0
            for i in range(s):
                p, q = a % 2, b % 2
                assert p == u % 2 and q == v % 2
                if i >= 2:
                    if h > k:
                        c = a-3**(h-k)*b
                        assert c % 2 == (p-q) % 2
                    code = 2*code + p
                h, k = h+p, k+q
                a, b, u, v = map(step, (a, b, u, v))
                if i == 1:
                    assert (h, k) == (1, 0)
                assert u-a == 3**(h+1)*2**(s-i-1)
                assert v-b == 3**(k+1)*2**(s-i-1)
            seen.add(code)
            count += 1
        assert len(seen) == 2**(s-2)
    return count


def check_odd_gaps():
    # Verify output residue, output stride and additive correction separately.
    count = 0
    for z in range(1, 4097):
        e = v2(z)
        for h in (0, 1, 4):
            l = 4
            modulus = 3**(h+l)
            y, r = z >> e, (z >> e) % 3**h
            S = 0
            for _ in range(l):
                g = v2(3*y+1)
                y = (3*y+1) >> g
                r = ((3*r+1)*pow(2**g, -1, modulus)) % modulus
                S += g
            assert y % modulus == r and y % 2
            assert 0 <= y*2**(e+S)-3**l*z <= 2**(e+2*S)
            w = z + 3**h*2**(e+S+1)
            for _ in range(e+S):
                w = step(w)
            assert w-y == 2*modulus
            count += 1
    return count


if __name__ == '__main__':
    assert __debug__
    clocks()
    print('Clock identities and reflection checked.')
    print(check_pair_words(), 'neighbor words checked in both directions.')
    print(check_odd_gaps(), 'odd-gap progression images checked.')
