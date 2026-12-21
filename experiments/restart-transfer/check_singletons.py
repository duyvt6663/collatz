"""Exact spot checks for the terminal chains and valuation estimates."""

from fractions import Fraction as Q


def valuation(z, p):
    assert z != 0
    if isinstance(z, Q):
        return valuation(z.numerator, p) - valuation(z.denominator, p)
    k = 0
    while z % p == 0:
        z //= p
        k += 1
    return k


def pullback(word):
    r, modulus = 2, 4  # terminal forbidden site
    for a in reversed(word):
        f, w, c = (3, 2, 1) if a == "A" else (9, 8, 0)
        modulus *= w
        r = (w * r + c) * pow(f, -1, modulus) % modulus
    return r, modulus


def exponent(r, modulus):
    """Find L = 1 + 6m with 9(1+13*3^L)/8 congruent to r."""
    assert modulus > 0 and (modulus & (modulus - 1)) == 0
    m, q = 0, 1
    while q < modulus:
        def matches(t):
            return 9 * (1 + 39 * pow(729, t, 16 * q)) % (16 * q) == 8 * (r % (2 * q))

        assert matches(m) != matches(m + q)
        if not matches(m):
            m += q
        q *= 2
    return 1 + 6 * m


def terminal(h, R, full=False):
    word = ("B" + "A" * h) * R
    r, modulus = pullback(word)
    L = exponent(r, modulus)
    assert L % 6 == 1
    assert 9 * (1 + 13 * pow(3, L, 8 * modulus)) % (8 * modulus) == 8 * r
    if full:
        assert L < 230000
        y = 1 + 13 * 2**L
        K, rem = divmod(y, 3)
        assert rem == 0 and 0 < K < 8 * 2**L
        z = 1 + 13 * 3**L
        assert z % 8 == 0
        x, s = 9 * z // 8, 27 * 3**L
        assert 24 * x == 27 + 13 * s and x % modulus == r
    else:
        x = r
    f, w = 9 * 3**h, 8 * 2**h
    g = Q(8 * (3**h - 2**h), f - w)
    x0 = x
    for i in range(R):
        assert x % 8 == 0
        y = 9 * x // 8
        for j in range(h):
            assert y % 2 == 1
            y = (3 * y - 1) // 2
        assert w * (y - g) == f * (x - g)
        assert valuation(x - g, 2) == (R - i) * (h + 3) + 1
        if full:
            assert w**i * (x - g) == f**i * (x0 - g)
            assert (x - g) * w**i == Q(13, 24) * s + (Q(9, 8) - g) * f**i
            assert valuation(x - g, 3) >= i * (h + 2)
            s *= f
        x = y
    assert x % 4 == 2
    return L


def interpolation(h, T):
    """Test a product with both a slope and a multiple root."""
    f = 9 * 3**h
    d = 3
    a = 2**3
    m = 2 + valuation(h + 2, 2) + T.bit_length() - 1
    N = 1 + valuation(a, 2) + d * m
    # 0, 1, 2 sites chosen as roots separately from testing points.
    for u in (1, 27, 3**32):
        exceptions = 0
        for i in range(T):
            t = u * pow(f, i, 2**N) % 2**N
            if a * (t - u)**2 * (t - u * f) % 2**N == 0:
                exceptions += 1
            if i:
                assert valuation(f**i - 1, 2) <= m
        assert 2 <= exceptions <= d


def main():
    phases = set()
    for h in range(1, 25):
        f, w = 9 * 3**h, 8 * 2**h
        for j in range(h + 1):
            p = 1 - Q(2**(h - j) * 3**j, f - w)
            assert valuation(1 - p, 2) == h - j and valuation(1 - p, 3) == j
            assert p not in phases
            phases.add(p)
        for T in (4, 15, 64, 128):
            interpolation(h, T)
    direct, modular = [], 0
    for h in range(1, 8):
        for R in (1, 2, 3, 4, 8, 16, 32, 64):
            L = terminal(h, R)
            modular += 1
            if L < 230000:
                assert terminal(h, R, full=True) == L
                direct.append((h, R, L))
    print("Terminal BA^h chains:", modular, "residue checks,", len(direct),
          "full integer checks. Distinct phases:", len(phases))


if __name__ == "__main__":
    main()
