"""One moving exponent, actual adjacent comparisons, and interval certificates."""

from fractions import Fraction as F
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
law = runpy.run_path(str(here / "retained.py"))
bias = runpy.run_path(str(here / "bias.py"))
base = law["base"]
advance, tau = (bias["prior"][k] for k in ("advance", "tau"))
FINE = F(1, 40_000_000)
BROAD = F(101, 1_000_000)


def exponent_pair(r, delta=FINE):
    d = F(31231, 12500)
    if r < 2 or not 0 < delta < d - 2:
        raise ValueError("require r >= 2 and 0 < shift < d - 2")
    return ((d - delta) * r) // 1, (d * r) // 1


def classify(r, y, delta=FINE):
    """Full, half, shifted full, forward change and reverse change for one base."""
    full, half = bias["compare_base"](r, y)
    j0, j1 = exponent_pair(r, delta)
    exps = bias["canonical_exponents"](r)
    assert j1 == exps[-1]
    end = 5 * r * r

    def hit(i):
        return tau(3 ** exps[i] * y, end - (2 * r if i == 4 else 0)) is not None

    gate = hit(0) and not hit(2) and hit(4) and not hit(7)
    assert full == (gate and hit(8))
    old = gate and tau(3**j0 * y, end) is not None
    return full, half, old, full and not old, old and not full


def ranks(k, b):
    if k < 0 or not 0 <= b < 2**k:
        raise ValueError("invalid low word")
    return advance(b, k)[1], 1 + advance(3 * b + 2, k)[1]


def change(u, E):
    """At u>0 the actual children get E+1 steps and the two images get E."""
    x = int(tau(2 * u + 1, E + 1) is not None) - int(tau(2 * u, E + 1) is not None)
    assert x == int(tau(3 * u + 2, E) is not None) - int(tau(u, E) is not None)
    return x


def sibling_sum(y, j0, j1, E, k, b, trits=None, *, budget=100_000):
    """Small finite replay only. Each trits[j] is a pair (length, residue)."""
    a, c = ranks(k, b)
    total, seen = F(0), 0
    for j in range(j0, j1):
        t, h = (0, 0) if trits is None else trits[j]
        if not 0 <= h < 3**t:
            raise ValueError("invalid ternary residue")
        step = 2**k * 3**t
        rep = b + 2**k * (((h - b) * pow(2**k, -1, 3**t)) % 3**t)
        lo = 3**j * y
        start = lo + (rep - lo) % step
        count = (lo + 3**j - start + step - 1) // step
        if not count:
            raise ValueError("empty level class")
        seen += count
        if seen > budget:
            raise ValueError("small replay budget exceeded")
        total += F(sum(change(start + i * step, E) for i in range(count)), count)
    return c - a, total


def certificates():
    x = law["scale"](law["ALPHA"], law["V"])
    f, half = law["survival"](x)
    v = tuple(law["POSITIONS"][i] + x[i] for i in law["FULL"])
    assert v[-1] == F(31231, 12500)
    ratio, distinct = base["ratio"], base["distinct"]

    def check(pair, lo, hi):
        assert F(lo) < pair[0] <= pair[1] < F(hi)

    check(ratio(f, half), "839.0017497879", "839.0017497880")
    for delta in (FINE, BROAD):
        w = v[-1] - delta
        old = distinct(*v[:-1], w)
        six = distinct(*v[:-1], w, v[-1])
        net = base["minus"](f, old)
        joined = base["groups"]([(u, u) for u in v[:-2]] + [(v[-2], w), (v[-1], v[-1])])
        assert joined[1] >= net[0] and joined[0] <= net[1]
        assert ratio(six, net)[1] < F(1, 661)
        if delta == FINE:
            check(ratio(old, half), "839.0016662862", "839.0016662863")
            assert ratio(old, half)[1] < F(503401, 600)
            check(ratio(net, half), ".00008350176", ".00008350177")
            assert ratio(net, f)[0] > F("9.95251e-8")
            assert ratio(base["add"](net, six), f)[1] < F("9.96756e-8")
            assert ratio(six, base["add"](six, net))[1] < F(1, 662)
        else:
            check(ratio(old, half), "838.66444471", "838.66444472")
            check(ratio(net, half), ".33730507", ".33730508")
            assert ratio(old, half)[1] < F(503201, 600)
    print(
        "Both shifts passed the rational bounds on old, net, forward and reverse counts"
    )


def certify_roll_back():
    """Uniform shifted upper on the full low-cost ball, via W14149 (6)."""
    displacement = (*law["ZERO"][:-1], -BROAD)
    rad2 = F("2.72e-11") / 2
    length = F("1.12e-5")
    assert 9 * rad2 < length**2
    a, b = law["survival"](displacement)
    e2 = law["error_squared"](displacement, length, law["ZERO"])
    cap = F("838.6665")
    gap = 1 - base["ratio"](a, b)[1] / cap
    assert gap > 0 and e2 * rad2 < gap**2
    assert cap + F(1, 3) + F(1, 6000) == 839
    print("On cost <= 2.72e-11 the shifted survival ratio is below 838.6665")


def check_finite():
    pairs = 0
    for k in range(9):
        for b in range(2**k):
            a, c = ranks(k, b)
            for z in (1, 17, 135):
                u = b + 2**k * z
                assert advance(2 * u, k + 1)[0] == advance(b, k)[0] + 3**a * z
                assert (
                    advance(2 * u + 1, k + 1)[0] == advance(3 * b + 2, k)[0] + 3**c * z
                )
                change(u, 130)
                pairs += 1
    assert ranks(2, 0) == (0, 2) and ranks(2, 2) == (1, 1)
    assert ranks(6, 56)[1] - ranks(6, 56)[0] == -1
    print(f"Checked {pairs} actual child pairs, with positive, zero and negative gaps")
    slides = 0
    for y in (21, 37):
        for k in range(5):
            for b in range(2**k):
                a, c = ranks(k, b)
                g, score = sibling_sum(
                    y, 4, 7, 90, k, b, {j: (1, j % 3) for j in range(4, 7)}
                )
                assert g == c - a and abs(score) <= 3
                # Independently telescope finite tables, including overlapping ends.
                for length in (0, 1, 3, 10):
                    f = [F(advance(y + i, 9)[0], 1 + y + i) for i in range(length + 10)]
                    lhs = sum(f[c : c + length]) - sum(f[a : a + length])
                    rhs = sum(f[i + length] - f[i] for i in range(min(a, c), max(a, c)))
                    assert lhs == (rhs if g > 0 else -rhs)
                    slides += 1
    print(f"Checked {slides} slides and 62 finite ternary progressions")
    for r in (2, 4, 8, 16, 23):
        for y in (2 ** (r * r), 2 ** (r * r + 1) - 1):
            for delta in (FINE, BROAD, F(1, 5)):
                full, half, old, up, down = classify(r, y, delta)
                assert full + down == old + up
                assert (600 * full <= 503401 * half) == (
                    600 * (up - down) <= 503401 * half - 600 * old
                )
    print("Checked the finite gate and count identities for 30 endpoint comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_finite()
    certificates()
    certify_roll_back()
