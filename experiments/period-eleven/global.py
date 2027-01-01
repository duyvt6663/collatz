"""Finite checks for Global.md. All colors below are temporary threshold tests."""

from fractions import Fraction
from itertools import product
from math import comb, factorial


def advance(x, t):
    j = 0
    for _ in range(t):
        p = x & 1
        j += p
        x = (x * 3**p + p) // 2
    return j, x


def signed_prefix():
    """Compute both conditional margins without assuming independent paths."""
    d, t = 5, 11
    n = t - d
    checks = 0
    for v in range(1 << d):
        a, b = advance(v, d)[0], 1 + advance(3*v, d)[0]
        pairs = []
        for k in range(1 << n):
            u = v + (k << d)
            pairs.append((advance(u, t)[0], 1 + advance(3*u, t)[0]))
        total = 0
        for c in range(-1, t+2):
            diff = sum((l <= c) - (r <= c) for l, r in pairs)
            same_z = sum(comb(n, z) * ((a+z <= c) - (b+z <= c)) for z in range(n+1))
            assert diff == same_z and diff * (b-a) >= 0
            total += diff
            checks += 1
        assert total == (b-a) * 2**n
    print(checks, "signed prefix counts")


def grid_lifts():
    """Condition on the exact exposed word. Compare the two sides of (8)."""
    k, t, n, s = 3, 4, 7, 2
    cut, grid = 9, range(1, 10, s)
    total = {i: sum(comb(n, z) for z in range(n+1)
                    if i+z <= cut < i+s+z) for i in grid[:-1]}
    for v in range(1 << (k+t)):
        diff = {i: 0 for i in total}
        for w in range(1 << n):
            x = (1 << 32) + (w << (k+t)) + v
            low = {i: i + advance((3**i*x) >> (k+t), n)[0] <= cut for i in grid}
            for i in diff:
                diff[i] += low[i] - low[i+s]
        assert diff == total
    print(len(total) * 2**(k+t), "conditional link expectations")


def charge():
    checked = 0
    for n in range(1, 6):
        for b in product((0, 1), repeat=n+1):
            delta = [x-y for x, y in zip(b, b[1:])]
            down = delta.count(-1)
            assert sum(map(abs, delta)) <= 2*down + 1
            if not down and 1 in delta:
                assert all(v == (j <= delta.index(1)) for j, v in enumerate(b))
            for scores in product((-2, 0, 1), repeat=n):
                lhs = sum(d*y for d, y in zip(delta, scores))
                assert lhs <= b[0] - b[-1] + 3*down
                checked += 1
    print(checked, "signed exceptional-link tests")


def example(xlow, early, c, low_is_one, expected):
    """One explicit strip of 336 positive integers with two destinations."""
    p, n, d, k = 4, 20, 1200, 70
    x = 2**(2*d+k) + xlow
    assert 0 <= xlow < 2**(k+d)
    # Even the largest errors at two different ages cannot bridge one unit
    # of the integer coefficient of x/2^(k+d).
    assert 2*(2**p+1)*3**d * 2**k < x
    cut = (n+d)//2
    end = {}
    for j in range(n+1):
        mid = (3**j * x) >> k
        for u in range(mid-7, mid+9):
            assert u not in end
            a, z = advance(u, early)
            b, y = advance(z, d-early)
            rank = j+a+b
            assert (j+a <= c) == (rank <= cut)
            assert (rank <= cut) == (y <= (5*3**cut * 2**d)//2)
            end[u] = (rank, y)
    tags = set(end.values())
    assert len(tags) == 2 and len(end) == 336
    colors = {u: (r <= cut) == low_is_one for u, (r, _) in end.items()}
    rev = [u for u in end if 3*u in end and colors[u] and not colors[3*u]]
    assert len(rev) == expected and len({(end[u], end[3*u]) for u in rev}) == 1
    assert 10000*expected > (8706 if low_is_one else 5374)*2**p
    print("Date", early, "cut", c, "-> final ranks", sorted(r for r, _ in tags),
          "with", len(rev), "formal reversals. No permanence test.")


def margins():
    # Use the lower endpoint from the separate rows.py depth-400 certificate.
    exp_lower = sum(Fraction(10**j, factorial(j)) for j in range(26))
    for g, a in ((26125, 8706), (16125, 5374)):
        assert g * (1 - 2/exp_lower) > 3*a
    assert (1 << 400) > 3**251  # 1+ (2.5+.01) log_2 3 < 5
    print("Two strict tail margins and the inherited-width inequality")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    signed_prefix()
    grid_lifts()
    charge()
    margins()
    # Literal lower bits. A common integer cutoff works in both examples.
    example(
        int("2d1de88d4d45d6bd64b0f24155e48a5e8416160facfb49cd1d47f2161e84d386"
            "1abd5dc0ae699527aae362c6c0ac72006037d09c4f525558d9e5b64633e8a518"
            "b3cf3527a280ccd291a42182fd56459584375618334edc57548d5f4e620f38f4"
            "9b20846c9025f8108797d6f2e7351df45ed8c55d5cb4226399227ae1d6f9f507"
            "a81949e60d93473ab434fed7e439fe07158ab795f381835b6913cd87684f34", 16),
        390, 198, False, 11)
    example(
        int("1e4c2ff04777c6a9006e772032180d382f23f99a60ee5a5487fe3eb9c270b5e5"
            "266648e418ab4b660ac3b077a62af1868f59e042e630a2b79fe01dc18fc53ef2"
            "6e553e8b7eb6c72678ab389bcd5e015de42b93bd412cd6c11910f68d2b6954da"
            "a9826c7fac668675d70c1a3256822ad546c5d9518a6b5ca9513dbafe52bf9f858"
            "e74df011fcd947d37e306098e7486c6601970e9fff41d48993a14bb459fdf", 16),
        151, 91, True, 20)
