"""Generate low bits with the exact six-count probabilities, or replay a word."""

from fractions import Fraction
from math import isqrt
from pathlib import Path
from random import Random
import runpy

prior = runpy.run_path(str(Path(__file__).resolve().with_name("replay.py")))
V = (-1, 2, -3, 6, -3, 0, -1, 0, 0)
ACTIVE = (0, 1, 2, 3, 4, 6)


def arms(r):
    if r < 2:
        raise ValueError("r must be at least two")
    s = r - 11 * min((r + 11) // 22, (r - 1) // 11)
    a, b, c, d = prior["probes"](r, r)
    ap, bp, cp, dp = prior["probes"](r, s)
    offset, j = prior["advance"](-17, 2 * r)
    return (a, ap, b, bp, j, cp, dp, c, d), offset


def parameters(r):
    m = isqrt(r**3)
    return m, 10**9 * m, 1896 * r


def canonical_exponents(r, k=474):
    """Comparison exponents for an unweighted base on the original octave."""
    if r < 2 or k not in (470, 474):
        raise ValueError("use r >= 2 and one of the two certified shifts")
    z = Fraction(14, 11)
    a, b, c, d = map(Fraction, ("1", "1.23662", "2", "2.49848"))
    h = (a, (a + z) / 2, b, (b + z) / 2, z, (c + z) / 2, (d + z) / 2, c, d)
    return tuple((r * (p + Fraction(k * i, 10**9))) // 1 for p, i in zip(h, V))


def compare_base(r, y, k=474):
    """Full and half indicators for one unweighted base at horizon 5 r²."""
    H = r * r
    if not 1 << H <= y < 2 << H:
        raise ValueError("base outside the octave")
    starts = [3**e * y for e in canonical_exponents(r, k)]
    starts[4] <<= 2 * r
    hits = [prior["tau"](u, 5 * H) is not None for u in starts]

    def win(indices):
        return tuple(hits[i] for i in indices) == (True, False, True, False, True)

    return win((0, 2, 4, 7, 8)), win((1, 3, 4, 5, 6))


def draw(r, rng=None, *, word=None, depth=None):
    """Return low word, sum of scores and optionally its integer weight.

    Supply either an RNG with randrange or a fixed word for exact replay.
    For a truncated prefix the bit probabilities use the original full length.
    """
    indices, offset = arms(r)
    m, M, k = parameters(r)
    n = m if depth is None else depth
    if not 0 <= n <= m or (word is None) == (rng is None):
        raise ValueError("need valid depth and one of rng or word")
    if word is not None and not 0 <= word < 1 << n:
        raise ValueError("word out of range")
    modulus = 1 << n
    slopes = [pow(3, indices[i], modulus) for i in ACTIVE]
    values = [offset % modulus if i == 4 else 0 for i in ACTIVE]
    w = total = 0
    weight = 1 if word is not None else None
    for t in range(n):
        score = sum(V[i] * (y & 1) for i, y in zip(ACTIVE, values))
        assert abs(score) <= 8 and all(a & 1 for a in slopes)
        if word is None:
            bit = int(rng.randrange(2 * M) >= M + k * score)
        else:
            bit = (word >> t) & 1
        w += bit << t
        chosen = -score if bit else score
        total += chosen
        if weight is not None:
            weight *= M + k * chosen
        modulus >>= 1
        for j, (y, a) in enumerate(zip(values, slopes)):
            state = y + bit * a
            p = state & 1
            values[j] = (((3 if p else 1) * state + p) >> 1) % modulus
            slopes[j] = (a * (3 if p else 1)) % modulus
    return w, total, weight


def check():
    count = 0
    for r, n in ((3, 5), (16, 10), (23, 10), (44, 10)):
        _, M, k = parameters(r)
        mass = 0
        indices, offset = arms(r)
        for w in range(1 << n):
            final, s, weight = draw(r, word=w, depth=n)
            counts = prior["ranks"](r, n, w)
            assert final == w and s == sum(a * b for a, b in zip(V, counts))
            # Independently rebuild the product from all actual parity lists.
            values = [3**j * ((1 << (r * r)) + w) for j in indices]
            values[4] += offset
            exact = 1
            for _ in range(n):
                score = sum(a * (b & 1) for a, b in zip(V, values))
                exact *= M + k * score
                values = [prior["advance"](x, 1)[0] for x in values]
            assert exact == weight
            mass += weight
            count += 1
        assert mass == (2 * M) ** n
    print(f"Weight, six-count score and prefix normalization verified on {count} words")
    rng = Random(14147)
    for r in (4, 16, 22, 37, 88):
        m, M, k = parameters(r)
        w, total, _ = draw(r, rng)
        assert draw(r, word=w)[:2] == (w, total)
        assert total == sum(a * b for a, b in zip(V, prior["ranks"](r, m, w)))
        assert min(canonical_exponents(r)) >= 0
        assert M >= 8 * k
    for r in (3, 16, 23):
        for k in (470, 474):
            for y in (1 << (r * r), (2 << (r * r)) - 1):
                times = [
                    prior["tau"](3**e * y, 5 * r * r) for e in canonical_exponents(r, k)
                ]
                center = times[4] is not None and times[4] + 2 * r <= 5 * r * r

                def ok(a, b, c, d):
                    return (
                        center
                        and times[a] is not None
                        and times[b] is None
                        and times[c] is None
                        and times[d] is not None
                    )

                assert compare_base(r, y, k) == (ok(0, 2, 7, 8), ok(1, 3, 5, 6))
    print("Unweighted comparison and the center time debit passed at 12 endpoints")
    print("Five complete low-word draws matched direct trajectory counts")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
