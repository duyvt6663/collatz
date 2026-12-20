"""Verify finite identities behind Ties.md using exact arithmetic.
Run python3 -IB check_ties.py. No asymptotic estimate is inferred by sampling.
"""

from fractions import Fraction as F
from functools import lru_cache
from collections import Counter


def T(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def scan(X, N):
    # candidate[n][y] = (corrected height, starts). Removing a losing prefix
    # improves the multiplier, so the omitted starts cannot be global rivals.
    cand = [{} for _ in range(2 * N + 1)]
    for u in range(1, X + 1):
        x, p = u, 1
        for n in range(1, 2 * N + 1):
            p *= 3 if x % 2 else 1
            x = T(x)
            if p <= 2**n or x * 2**n > X * p:
                break
            H = F(x * 2**n, p)
            item = cand[n].get(x)
            if item is None or H < item[0]:
                cand[n][x] = H, [u]
            elif H == item[0]:
                item[1].append(u)
    best = {}
    rows = []
    for n in range(1, 2 * N + 1):
        for y, (h, _) in cand[n].items():
            if y not in best or h < best[y][0]:
                best[y] = h, n
        if n % 2 == 0:
            k = n // 2
            rows.append({y: v for y, v in cand[k].items() if best[y][1] == k})
    return rows


@lru_cache(None)
def back(n, y):
    if not n:
        return F(1), (y,)
    h, starts = back(n - 1, 2 * y)
    candidates = [(h / 2, starts)]
    if y % 3 == 2:
        h, starts = back(n - 1, (2 * y - 1) // 3)
        candidates.append((3 * h / 2, starts))
    best = max(v for v, _ in candidates)
    return best, tuple(sorted(s for v, L in candidates if v == best for s in L))


def inverse_check():
    cells = 0
    for X, N in ((25, 6), (64, 7), (100, 8)):
        for n, row in enumerate(scan(X, N), 1):
            exact = {}
            for y in range(1, 1 + X * 3**n // 2**n):
                r, starts = back(n, y)
                if y / r <= X and all(
                    r > back(t, y)[0] for t in range(2 * n + 1) if t != n
                ):
                    exact[y] = y / r, list(starts)
                cells += 1
            assert exact == row
            back.cache_clear()
    print("PASS  inverse cells", cells)


def ties_163():
    # Both examples come from N163. At a reverse node of depth t, even
    # an all-odd extension through 68 cannot exceed p*3**(68-t)/2**68.
    # Compare this bound and the current score with 3**22/2**34.
    horizon = 68
    low = 3**22 * 2**34
    for y, a in [(139105294994, 76154559483), (184775702690, 101157272571)]:
        hits = []
        nodes = 0

        def visit(t, z, p):
            nonlocal nodes
            nodes += 1
            if p * 3 ** (horizon - t) < low:
                return
            if p * 2 ** (horizon - t) >= low:
                hits.append((t, z, p))
            if t < horizon:
                visit(t + 1, 2 * z, p)
                if z % 3 == 2:
                    visit(t + 1, (2 * z - 1) // 3, 3 * p)

        visit(0, y, 1)
        assert sorted(hits) == [(34, a, 3**22), (34, a + 4, 3**22)]
        H = F(y * 2**34, 3**22)
        assert a + 5 < H < a + 6
        print("PASS  N163", y, "inverse nodes", nodes, "ties", a, a + 4, "at date 34")


def check_paths(X, N):
    rows = scan(X, N)
    hist = Counter()
    states = 0
    maxrow = None
    for n, row in enumerate(rows, 1):
        occupied = set()
        for y, (h, starts) in row.items():
            if maxrow is None or len(starts) > maxrow[0]:
                maxrow = len(starts), n, y, h, starts
            hist[len(starts)] += 1
            assert starts == sorted(set(starts))
            for x in starts:
                assert starts[0] <= x <= h
                z, p = x, 1
                cost = F(0)
                for i in range(n):
                    if x == starts[0]:
                        assert z not in occupied
                        occupied.add(z)
                    if z % 2:
                        cost += F(2**i, 3 * p)
                        p *= 3
                    z = T(z)
                    assert p > 2 ** (i + 1)
                assert z == y and F(z * 2**n, p) == h
                assert h - x == cost and F(1, 3) <= cost <= F(n, 3)
            assert y not in occupied
            occupied.add(y)
        states += len(occupied)
        assert len(occupied) == len(row) * (n + 1)
        if n > 1:
            assert len(row) <= len(rows[n - 2])
    print("PASS  heights through", X, "dates through", N)
    print(
        "retained target and date pairs by number of tied starts", sorted(hist.items())
    )
    print("jointly distinct representative states summed over rows", states)
    print(
        "first example of maximum multiplicity (count, date, target, height, starts)",
        maxrow,
    )
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    inverse_check()
    check_paths(2**15, 100)
    ties_163()
