"""Finite controls for Algebraic.md, without asserting an asymptotic onset."""

from fractions import Fraction as F
from itertools import combinations


PRIMES = (2, 3, 5, 7, 11)


def part(n):
    n = abs(n)
    assert n
    value = 1
    for p in PRIMES:
        while n % p == 0:
            n //= p
            value *= p
    return value


def finite_product(x):
    """Product of local absolute values at PRIMES on a nonzero rational."""
    assert x
    return F(part(x.denominator), part(x.numerator))


def path(start):
    xs, rows, widths, scales = [start], [], [1], [1]
    while len(xs) < 150:
        x = xs[-1]
        if x % 2:
            f, w, d = 3, 2, 1
        elif x % 8 == 0:
            f, w, d = 9, 8, 0
        else:
            break
        rows.append((f, w, d))
        xs.append((f * x - d) // w)
        widths.append(widths[-1] * w)
        scales.append(scales[-1] * f)
    assert xs[-1] % 8 in (2, 4, 6)
    return xs, rows, widths, scales


def finite_record():
    x, rows, w, m = path(203364080531851927314033)
    assert len(rows) == 111
    lam = [F(a, b) for a, b in zip(m, w)]
    # Use the finite right endpoint as an exact scale for these identities.
    scale = x[-1] / lam[-1]
    delta = [n - scale * z for n, z in zip(x, lam)]
    for i, (f, width, d) in enumerate(rows):
        assert 0 <= delta[i] <= 1
        assert f * delta[i] == width * delta[i + 1] + d
        if d:
            assert delta[i] >= F(1, 3)
        else:
            assert delta[i] <= F(8, 9)
    for b in range(len(x)):
        for u, v in ((1, -1), (2, 1), (8, -3), (25, 48), (13, 26)):
            y = u * x[b] - v
            z = F(y, u) / lam[b]
            assert finite_product(z) == lam[b] * part(u) / part(y)
            product = (abs(y - scale * u * lam[b]) * (u * lam[b])
                       * finite_product(y) * finite_product(u * lam[b]))
            assert product == abs(u * delta[b] - v) * u / (part(y) * part(u))
    pairs = 0
    for a, b in combinations(range(len(x)), 2):
        diff = x[b] - x[a]
        product = (abs(diff - scale * (lam[b] - lam[a])) * lam[b] * lam[a]
                   * finite_product(diff) * finite_product(lam[b]) * finite_product(lam[a]))
        assert product == abs(delta[b] - delta[a]) / part(diff)
        assert (lam[b] - lam[a]).denominator == w[b]
        # Check every shared past and future through the maximal one.
        j = 0
        while b + j < len(rows) and rows[a + j] == rows[b + j]:
            j += 1
        forward = w[b + j] // w[b]
        j = 0
        while j < a and rows[a - j - 1] == rows[b - j - 1]:
            j += 1
        backward = m[a] // m[a - j]
        assert diff % (forward * backward) == 0
        mult = m[b] // m[a]
        width = w[b] // w[a]
        correction = mult * x[a] - width * x[b]
        assert 0 <= correction <= mult - width
        for r in (-1, 2, x[0]):
            obstruction = (mult - width) * r - correction
            assert obstruction != 0
            assert obstruction == mult * (r - x[a]) - width * (r - x[b])
        pairs += 1
    print(f"Record: {len(rows)} allowed rows and {pairs} site pairs checked.")



def pooled_digits():
    x, _, w, m = path(203364080531851927314033)
    totals = [0, 0, 0]
    for base in (2, 3, 5, 6, 10, 11):
        buckets = {}
        for j, v in enumerate(x):
            offset = 0
            while v >= base**3:
                buckets.setdefault(v % base**4, []).append((offset, j))
                v //= base
                offset += 1
        for group in buckets.values():
            pairs = list(zip(group, group[1:]))
            for (s, i), (t, j) in pairs[:100]:
                if s > t:
                    s, i, t, j = t, j, s, i
                d = base**(t-s)
                A, B = d*x[i], x[j]
                U, V = F(d*m[i], w[i]), F(m[j], w[j])
                assert U != V
                residue = B % base**t - A % base**t
                assert abs(residue) < base**t
                assert (B-A-residue) % base**(t+4) == 0
                assert min(A, B) >= base**(t+3)
                assert finite_product(U) * U == finite_product(V) * V == 1
                totals[0 if i == j else 1 if s == t else 2] += 1
    assert min(totals) > 0
    print("Digit matches: same state, same offset, neither:", totals)

def controls():
    for n in (12, 48, 192):
        # Different integer starts can give arbitrarily long simple words.
        first = 1 + 2**n
        xs = [1 + 2**(n-i) * 3**i for i in range(n+1)]
        assert xs[0] == first
        assert all(x % 2 and 3*x - 1 == 2*y for x, y in zip(xs, xs[1:]))
        assert all(part(y-x) == y-x for x, y in zip(xs, xs[1:]))
        # Also an arbitrarily strong hit at a chosen date with a moving input.
        t = pow(3**n, -1, 5**n)
        assert (1 + 2**n * t) > 1
        assert (1 + 3**n * t - 2) % 5**n == 0
    # A genuine 2-adic, noninteger AB cycle. Its real scale would be zero.
    a, b = F(9, 11), F(8, 11)
    assert (3*a-1)/2 == b and 9*b/8 == a
    for bits in range(4, 81):
        modulus = 2**bits
        den_inv = pow(11, -1, modulus)
        r, s = 9 * den_inv % modulus, 8 * den_inv % modulus
        assert r % 2 == 1 and s % 8 == 0
        assert (3*r-1-2*s) % modulus == (9*s-8*r) % modulus == 0
    print("Changing ordinary starts and the noninteger 2-adic AB cycle checked.")


if __name__ == "__main__":
    finite_record()
    pooled_digits()
    controls()
