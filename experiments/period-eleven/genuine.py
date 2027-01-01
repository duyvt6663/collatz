"""Replay different-age meetings and independent checks for Genuine.md.

Uses integer trajectories and finite counts throughout. Terminal tests
are temporary colors. No finite miss is classified as permanent.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

K, D = 70, 960
X = (1 << (2*D+K)) + int(
    "29e549d539c70c4e7ec721f2ba7331e7eb1fe7ec27a516f42d2713e9eae24d61"
    "0216ad6b8b6c7e120a44c300ade16902d7a2f32b1ba51ebefccf821b110941bb"
    "bf51f5431fb0701b1f46c3c35e08c38a825f1c3f6ab507756093e72cfb6ddc631"
    "06ca20912cdc0504408f5ab2e61cd0350ba5223a2b581e4642218d2d61a9341d7",
    16,
)


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def run(x, length):
    j = 0
    for _ in range(length):
        j += x & 1
        x = step(x)
    return j, x


def strip(x):
    rows = {}
    for j in range(21):
        q = (x*3**j) >> K
        for i in range(-7, 9):
            assert q+i not in rows
            rows[q+i] = (j, i)
    assert len(rows) == 336
    return rows


def tags(rows, n):
    out = {}
    for u, (j, _) in rows.items():
        count, state = run(u, n)
        out[u] = (j+count, state)
    return out


def links(rows):
    return [(u, 3*u) for u, (j, _) in rows.items()
            if j < 20 and 3*u in rows and rows[3*u][0] == j+1]


def directions(edges, side):
    return (sum(not side[u] and side[v] for u, v in edges),
            sum(side[u] and not side[v] for u, v in edges))


def verify(x, n, ranks, sizes, end_ranks, counts):
    rows = strip(x)
    data = tags(rows, n)
    lo, hi = sorted(set(data.values()))
    assert lo[0] == ranks[0] and hi[0] == ranks[1] and lo[1] < hi[1]
    side = {u: v == hi for u, v in data.items()}
    assert (336-sum(side.values()), sum(side.values())) == sizes
    edges = links(rows)
    assert directions(edges, side) == counts
    assert 10000*counts[0] > 5374*16 > 10000*counts[1]
    last = tags(rows, D)
    cutoff = 5 * 3**490 * 2**D // 2
    assert len(set(last.values())) == 2
    for u, (a, state) in last.items():
        assert a == end_ranks[side[u]]
        assert (state > cutoff) == (a > 490) == side[u]
    print(n, "steps,", sizes, "starts by side,", len(edges), "edges,", counts,
          "directions, final ranks", end_ranks)
    return lo[1], hi[1], rows, data


def paired():
    v = ((3**12 * X) >> K) - 3
    a, w = run(v, 77)
    assert a == 40
    y = (w * 2**K + 26)//27
    assert 2**(2*D+K) <= X < y < 2**(2*D+K+1)
    assert (27*y >> K) == w
    # Distinct (time, rank) coefficients inside either single strip
    # dominate the two additive errors for every age through D.
    assert (2*10*3**D << K) < X
    xlo, xhi, rx, tx = verify(X, 901, (435, 471), (80, 256), (464, 505), (11, 8))
    ylo, yhi, ry, ty = verify(y, 824, (422, 458), (266, 70), (490, 520), (10, 3))
    assert rx[v] == (12, -3) and ry[w] == (3, 0)
    assert tx[v][1] == xhi == ylo == ty[w][1]
    assert run(xhi, 59)[1] == run(v, D)[1]
    assert run(ylo, 136)[1] == run(w, D)[1]
    assert run(run(v, D)[1], 77)[1] == run(w, D)[1]
    assert xlo < xhi < yhi
    possible = set()
    for left, common, right in product((0, 1), repeat=3):
        colors = {xlo: left, xhi: common, yhi: right}
        def score(r, t):
            return sum(colors[t[u][1]] > colors[t[z][1]] for u, z in links(r))
        pair = score(rx, tx), score(ry, ty)
        assert min(pair) <= 8 and sum(pair) <= 18
        possible.add(pair)
    print("Eight assignments, reversal counts", sorted(possible))
    # Recompute from scratch on a shifted pair as an independent check.
    for z in (1, 2**1100 + 375):
        for x0, n, power, rows, data in ((X, 901, 0, rx, tx), (y, 824, 49, ry, ty)):
            new = strip(x0 + (3**power*z << (K+n)))
            actual = tags(new, n)
            lifted = {}
            for u, (j, off) in rows.items():
                u2 = u + (3**(power+j)*z << n)
                lifted[u] = u2
                assert new[u2] == (j, off)
                rank, state = data[u]
                assert actual[u2] == (rank, state + 3**(power+rank)*z)
            assert [(lifted[u], lifted[v]) for u, v in links(rows)] == links(new)
        assert 471 == 422+49
    assert Fraction(3, 2) < Fraction(3**49, 2**77) < Fraction(13, 8)
    print("Meeting at ages 901 and 824. Two further lift pairs verified.")


def buffer():
    # Recover the endpoint residue from the input trit class and the
    # positive gaps between odd departures. Check the joint count law.
    tests = 0
    for n in range(1, 10):
        for d in range(3):
            for seed in range(3**d):
                observed = Counter()
                for low in range(1 << n):
                    u = seed + 3**d * low
                    j, v = run(u, n)
                    shifted_j, shifted_v = run(u+(3**d << n), n)
                    assert (shifted_j, shifted_v) == (j, v+3**(j+d))
                    modulus = 3**(j+d)
                    observed[j] += 1
                    a = u
                    dates = []
                    for t in range(n):
                        if a & 1:
                            dates.append(t)
                        a = step(a)
                    first = dates[0] if dates else n
                    value = seed * pow(2**first, -1, modulus) % modulus
                    for t0, t1 in zip(dates, dates[1:]+[n]):
                        value = (3*value+1)*pow(2**(t1-t0), -1, modulus) % modulus
                    assert value == v % modulus
                    tests += 1
                assert all(observed[j] == comb(n, j) for j in range(n+1))
    print(tests, "joint residue and stride checks")
    assert 3**5 < 2**8  # alpha/32 < mu/4
    # Lower bound for Phi(sqrt(8)/32)-1/2, squared to keep rational data.
    z2 = Fraction(1, 128)
    assert z2 * (1-z2/6)**2 / (2*Fraction(22, 7)) > Fraction(35, 1000)**2
    print("Strict Gaussian margin above 3.5 percent")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    paired()
    buffer()
