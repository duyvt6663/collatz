"""Exact arithmetic tests for Suffix-records.md. Python 3.8+, no dependencies."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb


def ln(x):
    """Series with geometric tail, for rational x >= 1."""
    x = F(x)
    t = (x - 1) / (x + 1)
    assert 0 <= t < 1
    lo = 2 * sum(t**i / i for i in range(1, 129, 2))
    return lo, lo + 2 * t**129 / (129 * (1 - t * t))


def certificate():
    A = ln(2)
    B = ln(3)
    p = A[0] / B[1]
    q0 = F(".83658")
    # Upper tangent coefficient and lower bound on the magnitude of the slope.
    a = ln(1 / (1 - q0))[1] / A[0]
    b = ln(q0 / (1 - q0))[0] / A[1]
    for eta, threshold in [
        (F(1, 10**7), F(".157924")),
        (F(1, 20000), F(".157963")),
        (F(0), F(".157924")),
    ]:
        c = p - eta
        assert F(1, 2) < c < 1 and b > 0
        # a_exact - b_exact*c_exact is positive since 0<c<1 and a_exact>b_exact.
        assert a > b * c and (a + b * c - threshold) ** 2 < 4 * a * b * c
        print("Certified exponent below", threshold, "for penalty", eta)


def T(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def offset(positions, j):
    f = 0
    used = set(positions)
    for i in range(j):
        if i in used:
            f = 3 * f + (1 << i)
    return f


def params(n, eta):
    s = 0
    while n * 3 ** (s + 1) <= 2**n:
        s += 1
    for t in range(s + 1, n + 1):
        r, q = t - s, F(t, n) - eta
        J = n if q <= 0 else min(n, int(r / q))
        yield s, t, r, J


def candidates(n, eta):
    ys = {1}
    count = 0
    for s, t, r, J in params(n, eta):
        m = 3**r
        before = count
        for j in range(r, J + 1):
            for tail in combinations(range(1, j), r - 1):
                f = offset((0,) + tail, j)
                y = (f * pow(2**j, -1, m)) % m or m
                assert (2**j * y - f) % m == 0
                ys.add(y)
                count += 1
        assert count - before == comb(J, r)
    return ys, count


@lru_cache(None)
def inverse(y, n):
    if n == 0:
        return 0
    k = inverse(2 * y, n - 1)
    if y % 3 == 2:
        k = max(k, 1 + inverse((2 * y - 1) // 3, n - 1))
    return k


def trial(a, N, seeds):
    H = [F(0)]
    Y = [None]
    nwords = good = records = odd_checks = 0
    for n in range(1, N + 1):
        H.append(H[-1] + a(n) / n)
        eta = max((F(m, n - m) * (H[n] - H[m]) for m in range(1, n)), default=F(0))
        ys, k = candidates(n, eta)
        nwords += k
        Y.append((ys, eta))
    for seed in seeds:
        x, t, record = seed, 0, F(-1)
        odd = []
        for n in range(1, N + 1):
            if x % 2:
                odd.append(n - 1)
                t += 1
            x = T(x)
            score = F(t, n) + H[n]
            if score <= record:
                continue
            records += 1
            record = score
            ys, eta = Y[n]
            for m in range(n):
                assert sum(j >= m for j in odd) >= (n - m) * (F(t, n) - eta)
                odd_checks += 1
            if x * 2**n > 3**t * n:
                continue
            good += 1
            assert x in ys and inverse(x, n) >= t
    print(
        "words, records, suffix comparisons, eligible recoveries:",
        nwords,
        records,
        odd_checks,
        good,
    )
    assert good > 0


@lru_cache(None)
def winner(y, n):
    # Return the best odd count and least starting integer on ties.
    if n == 0:
        return 0, y
    k, z = winner(2 * y, n - 1)
    if y % 3 == 2:
        t, w = winner((2 * y - 1) // 3, n - 1)
        if t + 1 > k or (t + 1 == k and w < z):
            k, z = t + 1, w
    return k, z


def reweighted():
    eta = F(1, 10**7)
    cells = included = 0
    for n in range(1, 8):
        ys, _ = candidates(n, eta)
        best = {}
        for x in range(1, 6**n + 1):
            y, k = x, 0
            for _ in range(n):
                k += y % 2
                y = T(y)
            if y <= 3**n and (y not in best or k > best[y][0]):
                best[y] = k, x
        assert len(best) == 3**n
        for y, (k, x) in best.items():
            cells += 1
            assert winner(y, n) == (k, x)
            z, t, h, peak, first, weighted = x, 0, F(0), F(0), F(0), F(0)
            for j in range(1, n + 1):
                t += z % 2
                z = T(z)
                h += F(1, j)
                nxt = max(peak, F(t, j) + eta * h)
                factor = j * (nxt - peak) / eta
                if j == 1:
                    first = nxt
                else:
                    assert 0 <= factor <= (1 + eta) / eta
                    weighted += factor / j
                peak = nxt
            assert z == y and k == t and weighted == (peak - first) / eta
            if n >= 2 and factor > 0 and (y << n) <= n * 3**k:
                assert y in ys
                included += 1
    print(
        "inverse winners and record telescoping:",
        cells,
        "height-qualified late records:",
        included,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions enabled.")
    certificate()
    seeds = list(range(1, 1001)) + [2**i - 1 for i in range(2, 27)]
    reweighted()
    trial(lambda i: F(1, 10**7), 28, seeds)
    trial(lambda i: F(1, 20000), 28, seeds)
    trial(lambda i: F(1, i.bit_length()), 24, seeds)
    # Larger penalty on a smaller sample exercises more qualifying records.
    trial(lambda i: F(1, 4), 22, seeds)
