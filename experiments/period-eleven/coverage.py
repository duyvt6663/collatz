"""Exact finite checks for common coverage. Run python3 -I -B coverage.py."""
from fractions import Fraction


def orbit(x, n):
    k = 0
    while n:
        # Work on the low bits of blocks, then lift by the affine formula.
        t = min(n, 256)
        q, x = divmod(x, 1 << t)
        b = 0
        for _ in range(t):
            if x & 1:
                b += 1
                x = 3*x+1
            x >>= 1
        x += 3**b*q
        n -= t
        k += b
    return x, k


def table():
    old = [(0, i) for i in range(3)]
    maxima = []
    for j in range(1, 11):
        q = len(old)
        new = [(0, 0)]*(3*q)
        for v in range(1, 3*q):
            if not v % 3:
                continue
            best, witness = 4*j+1, 0
            for r in range(1, 4*j+1):
                if r >= best:
                    break
                w, rem = divmod((v << r)-1, 3)
                if rem or not w % 3:
                    continue
                e, a = divmod(w, q)
                n, y = old[a]
                if r+n < best:
                    best, witness = r+n, y+((3*e) << n)
            assert 0 < best <= 4*j and witness > 0 and witness % 3
            assert orbit(witness, best) == (v, j)
            new[v] = best, witness
        maxima.append(max(t for t, _ in new))
        old = new
    assert maxima == [4, 7, 10, 12, 14, 17, 19, 21, 23, 25]
    assert sum(bool(y) for _, y in old) == 118098
    print("Unit table through ten odds:", maxima, "final witnesses:", 118098)
    return old


def backward(v, K, tab):
    n, k = 0, K
    while k > 10:
        q, a = divmod(v, len(tab))
        j, y = tab[a]
        assert y and j <= 25
        v = y+((3*q) << j)
        n += j
        k -= 10
    while k:
        for r in range(1, 5):
            y, rem = divmod((v << r)-1, 3)
            if not rem and y % 3:
                v, n = y, n+r
                break
        else:
            raise AssertionError("missing unit predecessor")
        k -= 1
    assert n <= 5*K//2+20
    return v, n


def append_length(m, K):
    def enough(k):
        return 3**(2*(K+k)) >= 1 << (2*(32*m+21+k)+5*K)
    lo, hi = 0, 1
    while not enough(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    return hi


def simultaneous(tab):
    m = 3
    h, d = 256*m, 51200*m
    positions = [1, 2, 4, 5, 7, 8]
    u, K = 0, 1
    records = []
    for p in positions:
        z = p+(u << h)
        y, n = backward(z, K, tab)
        assert orbit(y, n) == (z, K)
        k = append_length(m, K)
        modulus = 3**k
        r = (-(y+1)*pow(1 << (h+n), -1, modulus)) % modulus
        u += r*3**K
        K += k
        b, rem = divmod(y+1+(r << (h+n)), modulus)
        assert not rem
        x = (b << k)-1
        assert orbit(x, n+k) == (p+(u << h), K)
        records.append((p, K, u, n+k, x))
    step = 3**K
    lo = 1 << (d-h)
    assert 0 <= u < step < lo
    for w in (u+((lo-u+step-1)//step)*step, u+((2*lo-u-1)//step)*step):
        assert lo <= w < 2*lo
        for p, a, v, n, x in records:
            t, rem = divmod(w-v, 3**a)
            assert not rem
            launch = x+(t << (h+n))
            assert 0 < launch <= 1 << (d-32*m) and n+h <= 96*h
            X = p+(w << h)
            assert orbit(launch, n) == (X, a)
            z, j = orbit(p, h)
            assert orbit(launch, n+h) == (z+3**j*w, a+j)
    print("Six positions, two common shifts at m=3. Trit counts and arrival ages:",
          [(a, n+h) for _, a, _, n, _ in records])


def constants():
    lo, hi = Fraction(25781, 16266), Fraction(24727, 15601)
    assert 2**lo.numerator < 3**lo.denominator
    assert 2**hi.numerator > 3**hi.denominator
    c = 0
    for top in [87, 310, 880, 2342, 6090, 15703]:
        c = (32+Fraction(3, 2)*c)/(lo-1)
        assert hi*c < top
    c1 = 32/(lo-1)
    s = 32+(Fraction(5, 2)-lo)*c1
    assert s < Fraction(82057, 1000) and hi*c1+2*s < 251
    assert (3*lo/4-1)*1024 > 193
    # ln(2) > 2(1/3 + (1/3)^3/3 + (1/3)^5/5)
    lb = 2*sum(Fraction(1, i*3**i) for i in [1, 3, 5])
    assert 512/(3*2**26*lb) < Fraction(37, 10**7)
    assert (5**8)*2 < 6**8 and hi < Fraction(8, 5)
    print("Exponent and clock inequalities passed")


def inverse_words():
    # Stop at the first reverse gain >=2 for a small test of Section 6.
    # The affine numerator f at reverse length n gives (2^n v-f)/3^k.
    todo = [(0, 0, 0)]
    while todo:
        n, k, f = todo.pop()
        if 3**k >= 2 << n:
            yield n, k, f
        elif n < 12:
            todo.append((n+1, k, 2*f))
            todo.append((n+1, k+1, 2*f+3**k))


def exercise_pair(left, right, w, h):
    n, k, f, z = left
    other, rank, g, zp = right
    q, D = rank-k, other-n
    assert q >= 0 and D >= 0 and 2*3**q < 3 << D and 3*3**q > 2 << D
    y, rem = divmod(((z+(w << h)) << n)-f, 3**k)
    yp, remp = divmod(((zp+(w << h)) << other)-g, 3**rank)
    assert y > 0 and yp > 0 and rem == remp == 0
    assert orbit(y, n) == (z+(w << h), k)
    assert orbit(yp, other) == (zp+(w << h), rank)
    c = 3**q*yp-(y << D)
    assert (c*pow(3**q, -1, 1 << D)-yp) % (1 << D) == 0
    # Conditional on the primary trits, the secondary trits are unique.
    base = w % 3**k
    ybase = (((z+(base << h)) << n)-f)//3**k
    v = (-(c+(ybase << D))*pow(1 << (h+n+D), -1, 3**q)) % 3**q
    assert w % 3**rank == base+v*3**k
    x, (xp, b) = y, orbit(yp, D)
    s = b-q
    d = xp-Fraction(3)**s*x
    for _ in range(n):
        e, ep = x % 2, xp % 2
        assert d.denominator % 2 and d.numerator % 2 == (e ^ ep)
        assert x != xp
        s += ep-e
        d = (3**ep*d+ep-Fraction(3)**s*e)/2
        x, xp = orbit(x, 1)[0], orbit(xp, 1)[0]
        assert xp == Fraction(3)**s*x+d
    assert s == 0 and d == zp-z


def paired():
    h = 4
    by_rank = {}
    tests = set()
    words = list(inverse_words())
    for n, k, f in sorted(words, key=lambda w: w[1]):
        for z in range(1, 32, 2):
            val = (f*pow(2**n, -1, 3**k)-z)*pow(2**h, -1, 3**k) % 3**k
            item = n, k, f, z
            for i in range(1, k+1):
                for w in by_rank.get((i, val % 3**i), []):
                    if w[3] == z or (i, k, w[3], z) in tests:
                        continue
                    exercise_pair(w, item, val+3**(k+20), h)
                    tests.add((i, k, w[3], z))
            by_rank.setdefault((k, val), []).append(item)
    assert tests and any(i < k for i, k, _, _ in tests)
    print("Small first crossings and paired trit/clock tests:", len(words), len(tests))


def long_runs():
    # Check the binomial restriction on an explicit pair of agreement runs.
    for bits in range(3, 129):
        mod = 1 << bits
        assert pow(3, 1 << (bits-2), mod) == 1
        assert pow(3, 1 << (bits-3), mod) != 1
    hits = 0
    for a in range(1, 257):
        for gap in [4, 8, 12, 16, 24, 32]:
            length = (gap & -gap).bit_length()-1
            E = gap >> length
            x, J = orbit(a, length)
            xp, Jp = orbit(a+gap, length)
            assert J == Jp and xp-x == E*3**J
            for v in range(1, 13):
                y, j = orbit(x, v)
                yp, jp = orbit(xp, v)
                if j != jp or y == yp or (yp-y) % 8:
                    continue
                f = (y << v)-3**j*x
                fp = (yp << v)-3**j*xp
                assert 3**(j+J)*E+fp-f == (yp-y) << v
                assert (3**(j+J)*E+fp-f) % (1 << (v+3)) == 0
                hits += 1
    assert hits
    print("Matched-gap congruences:", hits, "order checks through 128 bits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    constants()
    simultaneous(table())
    paired()
    long_runs()
