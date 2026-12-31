"""Rational enclosures and exact tests for floors of one moving trajectory."""

from fractions import Fraction as F
from pathlib import Path
from random import Random
import runpy

here = Path(__file__).resolve().parent
law = runpy.run_path(str(here / "retained.py"))
advance = runpy.run_path(str(here / "replay.py"))["advance"]
base, clock, survival = (law[k] for k in ("base", "clock", "survival"))
ratio, inside, minus = (base[k] for k in ("ratio", "inside", "minus"))
sq, scale, zero, V = (law[k] for k in ("sq", "scale", "ZERO", "V"))
delta = F(101, 10**6)


def shifted(x):
    return (*x[:-1], x[-1] - delta)


def certificate():
    # Apply one common linear form to the two ratios, in both directions.
    b = scale(law["LAMBDA"], law["P"])
    ell, radius = F("1.12e-5"), F("3.69e-6")
    assert 2 * radius**2 > F("2.72e-11") and 3 * radius < ell
    assert sq(b) < 69**2
    for point in (zero, shifted(zero)):
        assert law["error_squared"](point, ell, b) < F("0.061") ** 2
    c, z = F("0.061") * radius, 69 * radius
    l0, u0 = ratio(*survival(zero))
    l1, u1 = ratio(*survival(shifted(zero)))
    lower = (1 - z) * (l0 * (1 - c) - u1 / (1 - c))
    upper = (u0 / (1 - c) - l1 * (1 - c)) / (1 - z)
    inside((lower, upper), "0.33675", "0.33769")
    assert F("0.33675") > F(1, 3)
    assert u0 / ((1 - c) * (1 - z)) < F("839.3")
    assert F("0.33675") - F(1, 6000) > F("839.3") / 2500
    print("Difference on the ball inside (0.33675, 0.33769) in half units")

    assert sq(V) == 60
    x = scale(F("27.4e-6") / sq(V), V)
    cost = 2 * sq(x)
    assert F("2.50253333e-11") < cost < F("2.50253334e-11")
    a, j = survival(x)
    inside(ratio(a, j), "838.9940989", "838.9940990")
    early_x, jx = clock["probabilities"](F("7.1374"), x)
    assert jx == j and ratio(early_x, j)[0] > 838
    early, _ = clock["probabilities"](F("7.1374"), zero)
    n = minus(survival(zero)[0], early)
    q = minus(minus(a, survival(shifted(x))[0]), (j[0] / 3, j[1] / 3))
    assert n[0] > 0 and q[0] > 0
    inside(ratio(q, n), "0.01352520079", "0.01352520080")
    print("Cost", cost, "and conditional multiplier in (0.01352520079, 0.01352520080)")
    assert F("838.6665") + F(1, 6000) == F(2516, 3)


def entry(x, s, k, i, ell, b, t):
    """Return the adjusted rank and actual integer at virtual time t."""
    assert t >= s + i
    u, a = advance(x, s)
    y = ((3**ell * u) >> (k + i)) + b
    assert y > 0
    v, j = advance(y, t - s - i)
    return a + ell + j, v


def test_lifts():
    count = aligned = meetings = 0
    for k in (0, 3, 11):
        for t in (5, 13, 250):
            for w in range(32):
                x = (1 << 290) + pow(19, 210 + w, 1 << 285)
                tags = {}
                for s in range(4):
                    for i in range(3):
                        for ell in range(3):
                            for b in (-4, -1, 0, 1, 4):
                                p = (s, k, i, ell, b)
                                a, v = entry(x, *p, t)
                                for bit in (0, 1):
                                    high = x + ((4 + bit) << (t + k))
                                    aa, vv = entry(high, *p, t)
                                    assert aa == a and vv == v + (4 + bit) * 3**a
                                    assert (vv ^ v) % 2 == bit
                                child = entry(x, *p, t + 1)
                                assert child == (a + v % 2, advance(v, 1)[0])
                                if (a, v) in tags:
                                    assert child == tags[a, v]
                                    meetings += 1
                                tags[a, v] = child
                                count += 1
                aligned += len(tags) == 1
    assert meetings > 0
    print(
        count,
        "launches,",
        meetings,
        "duplicate tags,",
        aligned,
        "fully aligned samples at short times",
    )


def test_longer_wait():
    # Deterministic example, selected to exercise complete merger.
    generator = Random(53)
    for _ in range(2):
        x = (1 << 4120) + generator.getrandbits(4100)
    tags = set()
    for s in range(4):
        u, rank = advance(x, s)
        for i in range(3):
            for ell in range(3):
                for b in range(-4, 5):
                    tags.add((s + i, rank + ell, ((3**ell * u) >> i) + b))
    for t in range(4096):
        if len(tags) == 1:
            break
        tags = {
            (v, a, y) if v > t else (v + 1, a + y % 2, advance(y, 1)[0])
            for v, a, y in tags
        }
    assert t == 1876 and len(tags) == 1
    for s in range(4):
        for i in range(3):
            for ell in range(3):
                for b in range(-4, 5):
                    assert (t, *entry(x, s, 0, i, ell, b, t)) in tags
    print("All 324 launches agree at virtual date", t, "in the selected replay")


def ladder(x, s, k, p):
    """Enumerate the permutation at each level, for small p only."""
    u = advance(x, s)[0]
    target, c = advance(u, k)
    if not 1 <= p < c or p > 16:
        raise ValueError("use 1 <= p < c and p <= 16 for this finite replay")
    m = 1 << p
    a = (3**p * u) >> k
    for j in range(p, c):
        b = (3 ** (j + 1) * u) >> k
        d = b - 3 * a
        assert d in (0, 1, 2)
        assert (2 * (b // 2) + 1) - 3 * (2 * (a // 2) + 1) in (-2, 0, 2)
        row = []
        for i in range(m):
            v = a + 1 - m // 2 + i
            q, z = divmod(3 * i + 2 - d, m)
            w = b + 1 - m // 2 + z
            assert w == 3 * v + (1 - q) * m and q in (0, 1, 2)
            row.append((v, w))
        assert len(set(w for _, w in row)) == m
        yield j, row
        a = b
    assert 0 <= target - a


def test_ladders():
    # Synthetic interior labels test only the deterministic telescope.
    checks = paths = total = 0
    for p in range(1, 8):
        m = 1 << p
        k, length = 32, 20
        x = 2**230 + 123456789 * p
        seen = set()
        for s in range(length + 1):
            u = advance(x, s)[0]
            top, count = advance(u, k)
            if count <= p or top - ((3**count * u) >> k) > m // 2:
                continue
            delta = [0] * m
            for j, row in ladder(x, s, k, p):
                for v, w in row:
                    assert v not in seen and w > v
                    seen.add(v)
                    index = (v * pow(3, p - j, m)) % m
                    assert index == (w * pow(3, p - j - 1, m)) % m
                    low = j != p and v % 11 < 5
                    high = j + 1 == count or w % 11 < 5
                    delta[index] += int(high) - int(low)
                    checks += 1
            assert delta == [1] * m
            paths += m
            total += 1
    assert total > 50
    print(
        checks,
        "edges,",
        paths,
        "residue paths,",
        total,
        "ladders with artificial labels",
    )


if __name__ == "__main__":
    certificate()
    test_lifts()
    test_longer_wait()
    test_ladders()
