"""Integer tests of separation and the sharper directional bounds in Farey.md.

The orbit behavior of starts below B is a separate input.
Run with python3 -IB check_farey.py.
"""

S = 1 << 192


def log_bounds(q):
    """Bound S * log((q+1)/(q-1)) by integer endpoints."""
    # Integrate 2/(1-t*t) from 0 to 1/q. For q >= 2 the tail after
    # 96 terms is at most 2 / (193 * q**193 * (1 - q**-2)) < 1/S.
    assert q >= 2
    floor_sum = sum((2 * S) // (k * q**k) for k in range(1, 193, 2))
    return floor_sum, floor_sum + 97


L2, U2 = log_bounds(3)
L3, U3 = log_bounds(2)


def bounds(d, k):
    """Bound S * (d log 2 - k log 3)."""
    assert d > 0 and k >= 0
    return d * L2 - k * U3, d * U2 - k * L3


def certify(B, N, bad):
    """Check the last successful N and an explicit bad pair at N+1."""
    assert B > 0 and 1 <= N and 2 * N < 3 * B
    left, right = (1, 0), (1, 1)
    while left[0] + right[0] <= N:
        mid = (left[0] + right[0], left[1] + right[1])
        lo, hi = bounds(*mid)
        if lo > 0:
            left = mid
        else:
            assert hi < 0
            right = mid
    # The two columns are an integer basis, each with positive d.
    # No 0 < d <= N can have two positive or two nonpositive
    # coefficients. Opposite-signed log errors therefore add in modulus.
    assert left[0] * right[1] - right[0] * left[1] == 1
    assert left[0] + right[0] > N
    lower = min(bounds(*left)[0], -bounds(*right)[1])
    # For t > 0, t - t^2/2 < log(1+t) < t - t^2/2 + t^3/3.
    a, b = 2 * N, 3 * B
    assert lower * 6 * b**3 > S * (6 * a * b**2 - 3 * a**2 * b + 2 * a**3)
    # At date N+1, slopes 1/2^(N+1) and 3^k/2^(N+1+d) witness
    # failure of separation. No actual trajectories are asserted here.
    d, k = bad
    assert 0 < d <= N + 1 and 0 <= k <= d
    lo, hi = bounds(d, k)
    assert lo > 0 or hi < 0
    upper = max(abs(lo), abs(hi))
    a += 2
    assert upper * 2 * b**2 < S * (2 * a * b - a**2)
    print("B =", B, "last date =", N, "basis =", left, right, "next failure =", bad)


def sharp_check(B, N, p, q, e, f):
    """Check the block bound on the ordinary height and the resulting range."""
    from math import gcd

    # h/10^5 is a strict upper bound on log_3(2).
    h = 63094
    assert B > 0 and N >= 1 and 2**100000 < 3**h
    assert 100000 * L2 > 69314 * S
    if B == 1 << 31:
        length, drift, r, t, cost = 665, 1054, 10000, 20000, 481
        a, b, c = 761, 5000, 161
    else:
        length, drift, r, t, cost = 15601, 24727, 1000000, 50000, 11256
        a, b, c = 607, 4000, 3753
    # Grid perturbation and integral bound on the cost of a block.
    assert gcd(length, drift) == 1
    assert (r + 1) * (3 * B - 2 * N) > r * 3 * B
    u, v = 2**drift, 3**length
    assert t * max(u, v) < (t + 1) * min(u, v)
    assert ((r + 1) * (t + 1) * (138628 + 100000 * length)
            < cost * r * t * 138628)
    # H_j(u) - u <= (a / b) j + c.
    assert cost * h * b < a * 3 * 100000 * length
    assert 2 * cost + 3 < 6 * c
    # Opposite signs of the two basis errors distinguish j>l from j<l.
    assert 0 < p[0] <= N and 0 < q[0] <= N and p[0] + q[0] > N
    assert p[0] * q[1] - q[0] * p[1] == 1
    assert B * bounds(*p)[0] > S * e and -B * bounds(*q)[1] > S * f
    assert e * b > a * (N + p[0]) + b * c
    assert min(2 * e, e + f) * b > a * 2 * N + b * c
    assert f * b > a * N + b * c
    assert b * B * L2 > S * (a * 2 * N + b * c)
    print("Odd-input bound passed for B =", B, "dates through", N)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    certify(1 << 31, 50507, (50508, 31867))
    certify(20 << 58, 915219254, (630138897, 397573379))
    certify(1 << 68, 10439860590, (10439860591, 6586818670))
    certify(1 << 69, 10439860590, (10439860591, 6586818670))
    certify(1 << 70, 17926915393, (10439860591, 6586818670))
    certify(1 << 71, 35853830787, (10439860591, 6586818670))
    certify(1 << 72, 71707661574, (10439860591, 6586818670))
    sharp_check(1 << 31, 77900, (75235, 47468), (50508, 31867), 23471, 15601)
    sharp_check(20 << 58, 3390000000, (630138897, 397573379),
                (2878193827, 1815938122), 610146169, 7263398191)
    sharp_check(1 << 71, 103768467012, (10439860591, 6586818670),
                (93328606422, 58883794651), 23902553858, 34792886376)
