"""Exact finite checks for Rotation.md. Python 3.8+, standard library only."""

from fractions import Fraction as F
from functools import lru_cache


def T(y):
    return (3 * y + 1) // 2 if y % 2 else y // 2


@lru_cache(None)
def power(y):
    p = 1
    while 3 * p <= y:
        p *= 3
    return p


def lead(y):
    return int(y < 2 * power(y))


def parameters(q, r, K):
    d = F(2**q, 3**r)
    assert 1 < d and d**3 < 3
    assert d ** (K - 2) < 3 < d ** (K - 1)
    return d, 2 * q * K


def bounds(A, B, Q, E, maxima, q, r, K):
    d, L = parameters(q, r, K)
    checks = nonempty = 0
    for n in range(1, len(A) - L):
        N = n + L
        D = Q[n] - Q[N] + 2 * sum(E[n:N], F(0))
        assert D >= 0
        D1 = (1 + 3 / (d - 1)) * D

        def inc(signal, sgn):
            return max(
                [F(0)] + [sgn * (signal[t + 1] - signal[t]) for t in range(n, N)]
            )

        for sign in [1, -1]:
            assert maxima[N] <= 2 * Q[N] / K + q * D1 + q * L * inc(A, sign)
        assert (3 / d - 1) * maxima[N] <= q * inc(B, 1) + 3 * (1 - 1 / d) * Q[
            N
        ] + 3 * D1
        checks += 1
        nonempty += int(maxima[N] > 0)
    return checks, nonempty


def actual(X, N):
    # At corrected height <= X, origins through X are an exact search:
    # a winning or stronger rival has h >= its own initial value.
    forward = [{} for _ in range(2 * N + 1)]
    for u in range(1, X + 1):
        y = u
        numerator = 1
        parent = None
        for t in range(2 * N + 1):
            if y * (1 << t) > X * numerator:
                break
            row = forward[t]
            if y not in row or numerator > row[y][0]:
                row[y] = (numerator, parent)
            parent = y
            if y % 2:
                numerator *= 3
            y = T(y)

    @lru_cache(None)
    def inv(t, y):
        if t == 0:
            return 1
        v = inv(t - 1, 2 * y)
        if y % 3 == 2:
            v = max(v, 3 * inv(t - 1, (2 * y - 1) // 3))
        return v

    for t in range(7):
        for y in range(1, 3**t + 1):
            z = inv(t, y)
            assert forward[t].get(y, (0, None))[0] == (z if (y << t) <= X * z else 0)
    for filtered in (False, True):
        Q, A, B, E, maximum = [], [], [], [], []
        best = {}
        previous = {}
        edges = 0
        for n in range(N + 1):
            for s in [0] if n == 0 else [2 * n - 1, 2 * n]:
                for y, (num, _) in forward[s].items():
                    old, j = best.get(y, (0, 0))
                    if (num << j) > (old << s):
                        best[y] = (num, s)
            row = {
                y: F(num, y << n)
                for y, (num, _) in forward[n].items()
                if y <= 3**n and (not filtered or best[y][1] == n)
            }
            Q.append(sum(row.values(), F(0)))
            A.append(sum((v * lead(y) for y, v in row.items()), F(0)))
            B.append(sum((v * F(y, power(y)) for y, v in row.items()), F(0)))
            assert (6**n * B[-1]).denominator == 1
            maximum.append(max(row.values(), default=F(0)))
            if n > 0:
                birth = F(0)
                for y, v in row.items():
                    p = forward[n][y][1]
                    assert T(p) == y
                    assert power(y) * 3 ** lead(p) == power(p) * 3 ** (p % 2)
                    if p > 3 ** (n - 1):
                        birth += v
                    else:
                        assert p in previous and v == previous[p] * F(
                            3 * p, 3 * p + p % 2
                        )
                    edges += 1
                E.append(birth)
                assert Q[-1] <= Q[-2] + birth
            previous = row
        for spec in [(2, 1, 5), (5, 3, 8)]:
            print(
                "filtered",
                filtered,
                "height cap",
                X,
                "q",
                spec[0],
                "windows and nonempty terminals",
                bounds(A, B, Q, E, maximum, *spec),
            )
        print("edges", edges)


def reference():
    # Lossless model measures with rational 3^phase. Tests the inequality
    # with D exactly zero. These arrays are not Collatz trajectories.
    for values in [
        [(F(1), F(1))],
        [(F(2), F(1)), (F(3, 2), F(1, 2)), (F(11, 4), F(1, 8))],
    ]:
        A, B, Q, E, maximum = [], [], [], [], []
        for n in range(450):
            A.append(sum((w for t, w in values if t < 2), F(0)))
            B.append(sum((w * t for t, w in values), F(0)))
            Q.append(sum((w for t, w in values), F(0)))
            E.append(F(0))
            maximum.append(max(w for t, w in values))
            values = [(t * (3 if t < 2 else 1) / 2, w) for t, w in values]
        for spec in [(2, 1, 5), (5, 3, 8), (8, 5, 23)]:
            print(
                "model atoms",
                len(values),
                "q",
                spec[0],
                "windows and nonempty terminals",
                bounds(A, B, Q, E, maximum, *spec),
            )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the tests.")
    actual(2048, 100)
    reference()
