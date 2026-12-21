"""Exact arithmetic checks for consecutive restarts on a BA suffix.

Python 3.10+, standard library only. Run with assertions enabled.
"""
assert __debug__

PHASE = (5, 2, 1, 7, 9, 8, 4, 6, 3, 10)


def step(x):
    if x % 2:
        return (3*x-1)//2
    assert x % 8 == 0
    return 9*(x//8)


def lift(x, p, odd):
    w = 2 if odd else 8
    d = next(i for i in range(w) if (x+p*i) % w == int(odd))
    return step(x+p*d), (3 if odd else 9)*p, d


def periodic(count):
    """Check the cycle and its jump formula independently of a chosen start."""
    x, p = 13, 27
    for i in range(count):
        odd = i % 2 == 1
        c, e = PHASE[i % 10], PHASE[(i+1) % 10]
        assert 11*x == c*p + (9 if odd else 8)
        y, q, d = lift(x, p, odd)
        assert e*(2 if odd else 8) == c+11*d
        assert 11*y == e*q + (8 if odd else 9)
        change = y-(q//p)*x  # Signed jump = change / q.
        assert 11*change == (e-c)*q-(19 if odd else 63)
        assert e-c >= 2 or e-c <= -1
        assert 11*abs(change) > q
        assert 100*abs(change) >= 7*q
        x, p = y, q
    print("Alternating lift:", count, "edges, all jumps > 1/11 and >= 7/100.")


def exponent(b, n):
    """Find a = 1 mod 6 yielding at least n complete BA pairs after restart.

    At the next odd return y = 9^b (1+13*3^a)/8^b require
    11y = 9 mod 2^(4n+1). One BA period in return coordinates
    sends y to (27y-9)/16 and thus 11y-9 to 27(11y-9)/16.
    """
    assert b >= 1 and n >= 1
    bits = 3*b+4*n+1
    mod = 1 << bits
    target = ((9*8**b-11*9**b)*pow(11*13*9**b, -1, mod)) % mod
    assert target % 8 == 3
    a, inc = 1, 6
    v, delta = 3, pow(3, 6, mod)
    for k in range(3, bits):
        assert (v-target) % (1 << k) == 0
        assert (delta-1) % (2 << k) == 1 << k
        if (v-target) % (2 << k):
            a += inc
            v = v*delta % mod
        inc *= 2
        delta = delta*delta % mod
    assert a % 6 == 1
    assert 11*9**b*(1+13*pow(3,a,mod)) % mod == 9*8**b % mod
    return a


def concrete(a, n, expected_tail, forbidden, direct):
    """Exact full-integer example with two B steps preceding the restart."""
    assert exponent(2, n) == a
    u = 1+13*2**a
    assert u % 18 == 9
    # The A run is explicit since after j <= a steps the state is
    # 1+13*3^j*2^(a-j). All intermediate A images are 1 modulo 3.
    after_a = 1+13*3**a
    if direct:
        v = u
        for _ in range(a):
            assert v % 2
            v = step(v)
            assert v % 3 == 1
        assert v == after_a
    y = after_a
    for _ in range(2):
        assert y % 8 == 0
        y = step(y)
    assert y % 18 == 9
    assert (11*y-9) % (2*16**n) == 0
    x = step(y)
    # The first forced odd step lands at scale 27. Thereafter there
    # are a-1 As, two Bs, then the forced A at the first return.
    p = 27*3**a*9**2
    assert x < p
    readings = []
    checks = 0
    for j in range(2*n):
        odd = j % 2 == 1
        if not odd:
            assert x == step(y) and y % 18 == 9
            readings.append((13, 27))
        else:
            assert x % 18 == 9
            assert 16*(11*x-9) == 27*(11*y-9)
            y = x
        assert x % (2 if odd else 8) == int(odd)
        z, q, d = lift(x, p, odd)
        assert d == 0 and z == step(x)
        assert 100*abs(z-(q//p)*x) < q
        assert 24*abs(z-(q//p)*x) < q
        updated = []
        for v, s in readings:
            assert x % s == v and p % s == 0
            w, t, _ = lift(v, s, odd)
            assert z % t == w
            assert 11*abs(w-(t//s)*v) > t
            updated.append((w, t))
            checks += 1
        readings = updated
        x, p = z, q
    assert len(readings) == n and checks == n*(n+1)
    for row in expected_tail:
        assert row == 'A' and x % 2
        x = step(x)
    assert x % 8 == forbidden and forbidden in (2, 4, 6)
    print(f"u=1+13*2^{a}: A^{a} B^2 A (BA)^{n} {expected_tail} then {forbidden} mod 8.")
    print(f"  {n} restarts, {checks} restarted jumps > 1/11, "
          f"{2*n} aligned original jumps < 1/100.")


if __name__ == "__main__":
    periodic(1024)
    for b in (1, 2, 3, 5, 11, 20):
        for n in (*range(1, 33), 64, 128, 256):
            exponent(b,n)
    print("210 modular constructions checked through 256 BA pairs.")
    concrete(6475, 3, 'A', 2, True)
    concrete(399691, 4, '', 6, False)
