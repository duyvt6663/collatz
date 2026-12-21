"""Exact finite checks, independent of the Lean code. Run with Python 3.

The trajectory sample exercises the identities on open three-leg walks too.
The universal exclusion of cycles is proved separately in Lean.
"""
from fractions import Fraction


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


def small_starts():
    entries = {}
    for x in range(1, 350):
        y = x
        first = None
        for t in range(91):
            if y in (1, 2) and first is None:
                first = t
            if t < 90:
                y = step(y)
        assert y in (1, 2) and first is not None
        entries[x] = first
    slowest = [x for x, t in entries.items() if t == 90]
    assert slowest == [327]
    print("All 349 positive starts below 350 enter {1, 2} by step 90.")
    print("Only 327 requires all 90 steps.")


def separation():
    # The next power of two is computed directly at each K. There is
    # no exponent guess carried over from the preceding index.
    best = None
    need = (0, 0)
    for k in range(3, 10500):
        three = 3**k
        d = three.bit_length()
        gap = (1 << d) - three
        assert (1 << (d-1)) < three < (1 << d)
        by_height = (1 << (k//7)) - 1
        assert (by_height + 1)**7 <= 1 << k < (2*(by_height + 1))**7
        lhs = gap * max(350, by_height)
        rhs = 4 * three
        assert lhs > rhs
        if best is None or lhs * best[1] < best[0] * rhs:
            best = (lhs, rhs, k, d)
        if gap * by_height <= rhs:
            # Smallest m for which the strict comparison gap*m > rhs holds.
            need = max(need, (rhs//gap + 1, k))
    u, v, k, d = best
    assert need == (347, 41)
    print("All 10,497 short comparisons passed for 3 <= K < 10,500.")
    print("Minimum ratio gap * max(350, 2^(K//7)-1) / (4*3^K):",
          Fraction(u, v), "at K =", k, "and D =", d)
    print("Least uniform floor for this strict check:", need[0],
          "(forced at K =", str(need[1]) + ").")


def long_comparisons():
    j = 1500
    assert 8 * 10**306 * (16*j)**14 < 2**j - 1
    assert 100*(j + 1) <= 101*j and 101**14 < 2 * 100**14
    # At the base block, even the largest K has 2*K <= 16*j.
    assert 2 * (7*j + 6) <= 16*j
    print("Exponential base at j = 1,500 and induction comparison passed.")


def leg(x):
    y = x
    a = b = 0
    while y % 2:
        y = step(y)
        a += 1
    while y % 2 == 0:
        y = step(y)
        b += 1
    assert a and b and y > 0
    assert (x+1) % (1 << a) == 0
    assert (y << (a+b)) + (1 << a) == 3**a * (x+1)
    assert 3**a * x < y << (a+b) < 3**a * (x+1)
    assert y+1 <= (x+1)**2
    return y, a, b


def walks():
    closed = []
    product_tests = 0
    for m in range(1, 200000, 2):
        n, a, b = leg(m)
        r, c, d = leg(n)
        s, e, f = leg(r)
        k = a+c+e
        length = k+b+d+f
        shifted = (m+1)*(n+1)*(r+1)
        assert 1 << k <= shifted <= (m+1)**7
        assert (1 << (k//7)) <= m+1
        # Do not replace s with m unless this is an actual return.
        assert 3**k * m*n*r < (n*r*s) << length < 3**k * shifted
        if 4 <= m <= min(n, r):
            assert shifted <= (m+4)*n*r
            product_tests += 1
        if s == m:
            assert 3**k < 1 << length
            closed.append((m, n, r, a, b, c, d, e, f))
    assert closed == [(1,)*9]
    print("100,000 odd starts below 200,000 passed the three-leg identities.")
    print("Product error checked on", product_tests, "ordered triples with m >= 4.")
    orbit = [1]
    for _ in range(7):
        orbit.append(step(orbit[-1]))
    assert orbit == [1, 2]*4
    valleys = [i+1 for i in range(6) if orbit[i] > orbit[i+1] < orbit[i+2]]
    assert valleys == [2, 4, 6]
    assert len(set(orbit[:6])) == 2 < 6
    print("Only sampled closed walk was 1 -> 2 -> 1 repeated three times.")
    print("Three valley dates, two distinct states, period six is not primitive.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    small_starts()
    separation()
    long_comparisons()
    walks()
    print("All finite checks passed. The sample alone proves no universal exclusion.")
