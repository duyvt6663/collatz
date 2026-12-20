"""Exact checks for Fractional-grid.md. Python 3.9+, standard library only.

The small algebra tests use scaled dimensions and unrestricted integer
coefficients. They test identities, not the asymptotic existence argument.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from random import Random


def ln_unit(x):
    """Enclose ln(x), 1 <= x <= 2, with a geometric remainder."""
    x = Q(x)
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**i / i for i in range(1, 96, 2))
    return lo, lo + 2 * z**97 / (97 * (1 - z * z))


def binary(x):
    x, shift = Q(x), 0
    while x >= 2:
        x /= 2
        shift += 1
    low, high = ln_unit(x)
    a, b = ln_unit(2)
    return shift + low / b, shift + high / a


def outward(lo, hi):
    assert 0 <= lo <= hi
    scale = 10**15

    def fmt(n):
        return f"{n // scale}.{n % scale:015d}"

    return f"[{fmt((lo * scale) // 1)}, {fmt(-((-hi * scale) // 1))}]"


def constants():
    D, R, u, delta = map(Q, (".9999", "2.8989", ".58494", ".05982"))
    H, K = 10**9, 10**6  # lower bounds for h and K
    lo = Q(".7539")
    assert (D * K).denominator == (R * K).denominator == (lo * K).denominator == 1
    assert D - lo == Q(".246")
    assert 10**15 == H * K
    al, ah = binary(3)
    assert Q("1.58496") < al <= ah < Q("1.58497")
    assert 2 * ah < Q("3.17")
    # (M+1)/h <= 10^-9 and log(m+2) <= m+1.
    assert Q(1, H) < Q(1, K)
    assert Q("3.17") * (Q(1, 53) + Q(1, K)) + Q(4, H) < delta
    assert 0 < 2 * delta < u
    assert 12 + 18 + 27 <= 81 and 2 * 81 + 1 <= 2**8
    surplus = D * (2 * u - delta) + (D - lo) * (u - 2 * delta) - (R - D) * (u + delta)
    assert surplus == Q(".000013554") and surplus * H > 8 * (R - D)
    gap = Q(".58495") - D * Q(".585")
    assert gap == Q(".0000085") and gap * K == Q("8.5")
    # Same-row separation exceeds u*h by >2 bits for every h>=H.
    f = Q(".58496")
    assert f > u and (f - u) * H - f > 2
    assert f * (H - 1) > 1 and Q("8.5") > f
    # Hence the geometric sum of smaller upper terms is <1/2.
    # The bottom row costs at most 162 * 2^((u+delta)h).
    assert (Q("8.5") - u - delta) * H > 8 and 162 + 16 + 16 + 32 <= 2**10
    # The cubic row starts at lo*K. The first such term incurs
    # at most one extra binary digit from rounding the power down.
    top = 3 * Q(".58501") - f * lo
    assert top > 2 * Q(".58501")
    sizegap = R - Q("1.585") * D - top
    assert sizegap == Q(".000029844")
    assert sizegap * K > u + delta and (sizegap * K - u - delta) * H > 11
    assert Q(".58496") - Q("1.585") / K > Q(".58495")
    assert Q(".58497") + Q(1, K) < Q(".58501")
    print("PASS numerical margins. Record surplus", surplus, "size gap per s", sizegap)
    bounds = []
    for bins, step in [(20, "6.185"), (53, "3.8989")]:
        low, high = binary(bins)
        v, w = binary(Q(step))
        bounds.append((1 / (2 * high * w), 1 / (2 * low * v)))
        print(f"{bins} bins", outward(*bounds[-1]))
    (a, b), (c, d) = bounds
    assert Q(".04400877") < a <= b < Q(".04400878")
    assert Q(".04446") < Q(".0444670040496") < c <= d < Q(".0444670040497")
    print("Relative improvement (%)", outward(100 * (c / b - 1), 100 * (d / a - 1)))


def grid():
    """Two simultaneous fractional coordinates, with K a multiple of 10^6."""
    rng = Random(6100)
    count = 0
    for _ in range(48):
        s = 10**21 + rng.randrange(10**12)
        L = (28989 * s) // 10000
        p = rng.randrange(1, L + 1)
        t = rng.randrange(p)
        seen = {}
        for j in range(53**2 + 1):
            key = tuple((10**6 * j * r % s) * 53 // s for r in (t, p))
            if key in seen:
                K = 10**6 * (j - seen[key])
                break
            seen[key] = j
        else:
            raise AssertionError("missing grid collision")
        h = Q(s, K)
        assert 10**6 <= K <= 10**6 * 53**2 and h >= 10**9
        for r in (t, p):
            ell = (2 * K * r + s) // (2 * s)
            assert 53 * abs(K * r - ell * s) < s
            off = r - ell * s // K
            assert abs(off) <= h / 53 + 1 and abs(off) <= (Q(1, 53) + Q(1, 10**6)) * h
        count += 1
    print("PASS", count, "two-coordinate grid collisions")


def null_vector(a, b):
    """A nonzero integral vector orthogonal to two length-three rows."""

    def cross(u, v):
        return tuple(u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3))

    v = cross(a, b)
    if not any(v):
        u = a if any(a) else b
        v = cross(u, (1, 0, 0)) if any(u) else (1, 1, 1)
        if not any(v):
            v = cross(u, (0, 1, 0))
    g = gcd(*v)
    assert g > 0
    return tuple(x // g for x in v)


def identities():
    D, R = 3, 6  # two recorded coefficients, at indices 4 and 5
    rng = Random(2761)
    counts, factors = Counter(), Counter()
    for h in map(Q, ("9/4", "19/6", "13/3", "39/7", "24/5", "7", "21/5", "14/3")):
        L = int(R * h)
        TWO = 1 << L
        ex = [int(i * h) for i in range(3 * R + D + 1)]
        z = [Q(2, 3) ** t for t in ex]

        def value(row):
            return sum((v * z[i] for i, v in enumerate(row)), Q(0))

        # Compute all grouping multipliers independently of the data.
        mult = {}
        for q in (2, 3, 4):
            for idx in product(*([range(R + 1)] * (q - 1) + [range(D + 1)])):
                r = sum(idx)
                e = ex[r] - sum(ex[i] for i in idx)
                factor = 8 * Q(3, 2) ** e
                assert 0 <= e < q and factor in (8, 12, 18, 27)
                direct = Q(8)
                for i in idx:
                    direct *= z[i]
                assert direct == factor * z[r]
                mult[idx] = int(factor)
        for w in [1, 2, 3, 6, 27, 31, 2**16, 2**17 - 1] + [
            rng.randrange(1, 10**9) for _ in range(8)
        ]:
            state, evens = w, []
            for p in range(L + 1):
                d = rng.choice([1, 3, 5, 7, 11])
                a = d * state + rng.choice([-1, 0, 1]) * (1 << (L - p))
                if p == L:
                    a, d = 0, 1
                assert d > 0 and d % 2 and (d * state - a) % (1 << (L - p)) == 0
                m = len(evens)
                dates = evens + [p]
                indices = [
                    min(range(R + 1), key=lambda i: abs(t - ex[i])) for t in dates
                ]
                offsets = [t - ex[k] for t, k in zip(dates, indices)]
                E = max(map(abs, offsets))
                C = d * 6**E
                Y = C * (w + 1)
                A = [0] * (R + 1)
                counts["repeated grid powers"] += len(indices) - len(set(indices))
                for i, (k, e) in enumerate(zip(indices, offsets)):
                    counts["positive offsets"] += e > 0
                    counts["negative offsets"] += e < 0
                    cost = Q(2, 3) ** e * 6**E
                    assert cost.denominator == 1 and cost <= 9**E
                    A[k] += int(cost) * 3**i * (d if i < m else -(a + d))
                mass = sum(map(abs, A))
                assert max(C, mass) <= (m + 2) * max(abs(a), d) * 3**m * 9**E
                Av = value(A)
                assert Y + Av == C * Q(1 << p, 3 ** (p - m)) * (state - Q(a, d))
                assert (Y + Av).denominator % 2 and (Y + Av).numerator % TWO == 0

                # Each column represents one upper digit. Combine three
                # columns to annihilate the two high records exactly.
                def column(j, i):
                    out = [0] * len(z)
                    support = [v for v, x in enumerate(A) if x]
                    for idx in product(support, repeat=j):
                        f = mult[idx + (i,)]
                        factors[j + 1, f] += 1
                        out[sum(idx) + i] += f * prod(-A[v] for v in idx)
                    assert value(out) == 8 * (-Av) ** j * z[i]
                    return out

                # The cubic row is supported only at D in this scaled test.
                ij = [(1, rng.randrange(D + 1)), (2, rng.randrange(D + 1)), (3, D)]
                cols = [column(*pair) for pair in ij]
                v = null_vector(*([col[r] for col in cols] for r in range(D + 1, R)))
                P = [[0] * (D + 1) for _ in range(4)]
                for (degree, idx), digit in zip(ij, v):
                    P[degree][idx] += digit
                assert any(P[1]) or any(P[2]) or any(P[3])
                assert not any(P[3][:D])
                counts["nonzero cubic digits"] += P[3][D] != 0
                G = [
                    sum(digit * col[r] for digit, col in zip(v, cols))
                    for r in range(len(z))
                ]
                assert not any(G[D + 1 : R])
                assert max(map(abs, G)) <= sum(
                    f * mass**j * max(map(abs, P[j]))
                    for j, f in enumerate((12, 18, 27), 1)
                )
                P[0] = [-g for g in G[: D + 1]]
                P0, P1, P2, P3 = map(value, P)
                tail = sum((G[i] * z[i] for i in range(R, len(G))), Q(0))
                assert P0 + 8 * (-Av * P1 + Av**2 * P2 - Av**3 * P3) == tail
                assert tail.denominator % 2 and tail.numerator % TWO == 0
                J = 3 ** ex[D] * (P0 + 8 * (Y * P1 + Y**2 * P2 + Y**3 * P3))
                assert J.denominator == 1 and J.numerator % TWO == 0
                counts["nonzero J"] += J != 0
                counts["nonzero tails"] += tail != 0
                counts["cut and cancellation identities"] += 1
                if state % 2 == 0:
                    evens.append(p)
                    state //= 2
                else:
                    state = (3 * state + 1) // 2
    assert set(factors) == {
        (2, 8),
        (2, 12),
        (3, 8),
        (3, 12),
        (3, 18),
        (4, 8),
        (4, 12),
        (4, 18),
        (4, 27),
    }
    assert all(k > 0 for k in counts.values())
    print("PASS exact algebra at scaled dimensions")
    for label, count in sorted(counts.items()):
        print(label, count)
    for (q, f), count in sorted(factors.items()):
        print(f"{q} grid powers, multiplier {f}, uses {count}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    constants()
    grid()
    identities()
