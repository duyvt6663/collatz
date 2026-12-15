"""Replay the finite evidence and the two conditional certificates in REPORT.md.

The search logs supply the upper bounds. verify.cpp independently checks
attainment and the slowest descents, not exhaustiveness of the searches.
No worker tables or precomputed certificate output are used here.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate, pairwise
from math import comb
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("Run the checker with assertions enabled")

HERE = Path(__file__).resolve().parent
X = 2**71
LIMIT = 140
SCALE = 10**18
G = 584962500721156182
CUTS = (1, 4640282259296926456, 27444133206411171953, 77692117359936589403,
        205632218873398596256, 7941964418702608664581, 10**32)

# The 24 inputs on the path to F_78(136), then the remaining inputs
# from the referee's trace_used.py at M = 136. Only the keys are fixed.
shorter = {
    (2, 60821), (2, 97951), (2, 151960), (2, 247533), (2, 384012),
    (2, 647476), (2, 1039710), (2, 1600000), (2, 2540000), (2, 5888465),
    (3, 1371), (3, 2228), (3, 3499), (3, 5582), (3, 8903), (3, 14197),
    (3, 22633), (3, 36078), (4, 198), (4, 320), (4, 527), (4, 852),
    (5, 78), (5, 120),
}
full = shorter | {
    (2, 220), (2, 605117), (2, 971691), (2, 4015000),
    (3, 269), (3, 358), (3, 432), (3, 697), (3, 1129), (3, 1834),
    (3, 2982), (4, 81), (4, 125),
}


@dataclass(frozen=True)
class Result:
    maximum: int
    word: tuple[int, ...]
    seconds: float
    steps: int = -1  # -1 for unrestricted searches
    slow: tuple[int, ...] = ()
    hits: int = 0
    checksum: int = 0
    squares: int = 0


def pairs(lines):
    slices = defaultdict(list)
    for line in lines:
        mode, *numbers, seconds = line.split()
        n, lo, hi, t, best, a, d, b, hits = map(int, numbers)
        assert mode == "pair" and 1 <= lo <= hi <= n <= 6000000
        assert t == max(1, n.bit_length() - 6)
        if hits:
            assert hits > 0 and lo <= a <= hi and min(d, b) > 0
            assert best == a + b >= n + t
        else:
            assert best == a == d == b == 0
        slices[n].append((lo, hi, best, (a, d, b), float(seconds)))

    for n, parts in slices.items():
        last = best = 0
        seconds = 0.0
        for lo, hi, value, word, elapsed in sorted(parts):
            assert lo == last + 1, (n, last, lo)
            last = hi
            seconds += elapsed
            if value > best:
                best, winner = value, word
        assert last == n and best > n
        yield (2, n), Result(best, winner, seconds)


def window(line):
    header, counts, *extra, seconds = line.split("|")
    mode, *fields = header.split()
    r, n, t, best, *word = map(int, fields)
    terminal, prefixes, tested, hits, checksum, squares = map(int, counts.split())
    assert 3 <= r <= 5 and 1 <= n <= 37000 and 1 <= t <= 32
    assert len(word) == 2*r - 1 and min(word) > 0
    assert best == sum(word[::2]) >= n + t
    assert terminal == sum(comb(n-1, i) for i in range(2*r-4))
    expected = 0
    if r >= 4:
        # One visit per prefix per choice of D at fixed total fall f.
        expected = sum(comb(f-1, r-3) * comb(n-f-1, r-2) * (16 if f < 16 else 1)
                       for f in range(r-2, n-r+2))
    assert prefixes == expected and tested >= terminal and 0 < hits <= tested
    assert 0 <= checksum < 2**64 and 0 <= squares < 2**64
    steps, slow = -1, ()
    if mode == "cap":
        assert t == 1 and len(extra) == 1
        steps, *slow = map(int, extra[0].split())
        assert steps >= 0 and len(slow) == 2*r - 1 and min(slow) > 0
        assert n < sum(slow[::2]) <= best
    else:
        assert mode == "max" and not extra
    return (r, n), Result(best, tuple(word), float(seconds), steps, tuple(slow),
                          hits, checksum, squares)


def read_logs():
    results = dict(pairs((HERE / "pair-slices.log").read_text().splitlines()))
    for name in ("small", "triples", "longer"):
        for line in (HERE / (name + ".log")).read_text().splitlines():
            key, result = window(line)
            assert key not in results
            results[key] = result
    assert len(results) == 51 and full <= results.keys()
    assert {k for k, v in results.items() if v.steps >= 0} == {
        (4, 78), (4, 81), (4, 120), (4, 125), (5, 78), (5, 120)}
    return results


def verify(rows):
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    output = subprocess.check_output([HERE / "verify"], input=data, text=True)
    assert output == f"{len(rows)} witnesses checked\n"
    print(output, end="")


def log_bounds(v):
    z = Fraction(v-1, v+1)
    lower = 2 * sum(z**j / j for j in range(1, 400, 2))
    return lower, lower + 2*z**401 / (401 * (1-z*z))


def ranges():
    l2, u2 = log_bounds(2)
    l3, u3 = log_bounds(3)
    delta_lo, delta_hi = l3/u2, u3/l2
    # Rounded height increment, log error, and Rhin ceiling (REPORT.md,
    # using Bařina and Simons–de Weger Lemma 12 as external assumptions).
    delta_bound = 1 + Fraction(G, SCALE)
    assert delta_hi < delta_bound and SCALE < X and 3*l2 > 2
    assert Fraction("13.3") * Fraction("0.46057") < 9*l2
    assert LIMIT < 256 and CUTS[-1] < 2**107
    assert (18 + 14*107) * sum(delta_bound**i for i in range(LIMIT)) < CUTS[-1]

    # Stern–Brocot walk. The +1 makes P/K > delta, hence the upper
    # neighbor gives the required lower bound on P ln 2 - K ln 3.
    p, q, r, s = 1, 1, 2, 1
    assert CUTS[0] == 1 and all(a < b for a, b in pairwise(CUTS))
    gaps = {}
    for start, end in pairwise(CUTS):
        while q + s < end:
            a, b = p + r, q + s
            if a < b * delta_lo:
                p, q = a, b
            else:
                assert a > b * delta_hi, "insufficient log precision"
                r, s = a, b
        assert r*q - p*s == 1 and max(q, s) < end <= q+s
        assert p*u2 < q*l3 and r*l2 > s*u3
        gaps[start] = X * (r*l2 - s*u3)
        print("start", start, "neighbors", p, q, r, s)
    return gaps


def capacity(height, grid):
    """Bound each prefix from a minimum below 2**height, then monotonize."""
    f = [0]
    # y[i] = SCALE * Y_i, with upward rounding in both error terms.
    y = [height * SCALE]
    for t in range(1, LIMIT+1):
        best = f[-1] + y[-1] // SCALE
        for (r, n), bound in grid.items():
            if r <= t and y[t-r] <= n * SCALE:
                best = min(best, f[t-r] + bound)
        f.append(best)
        y.append((height-t)*SCALE + G*best + t)
    return list(accumulate(f, max))


def charge(m, start, capacities):
    # Cutting at j minima bounds K by the longest arc and j-1 others.
    # Charge all m ranks even if some are absent.
    ranks = Counter()
    for j in range(1, m+1):
        height = max((h for h, f in capacities.items()
                      if f[m-j+1] + (j-1)*f[m//2] < start), default=71)
        ranks[height] += 1
    return sum(Fraction(count * X, 2**h) for h, count in ranks.items()), dict(ranks)


def certificate(grid, heights, gaps, verbose=True):
    capacities = {h: capacity(h, grid) for h in heights}
    if verbose:
        for h, f in capacities.items():
            print("H", h, "F(68),F(136),F(137)", f[68], f[136], f[137])
    strongest = 0
    for m in range(1, LIMIT+1):
        excluded = True
        for start, lower in gaps.items():
            upper, ranks = charge(m, start, capacities)
            closed = upper <= lower
            excluded &= closed
            if verbose and m in (136, 137):
                # Only the printed approximations use floating point.
                print(m, start, format(float(lower), ".12g"), format(float(upper), ".12g"),
                      ranks, "closed" if closed else "open")
        if excluded:
            strongest = m
    return strongest + 1


def main():
    results = read_logs()
    rows = []
    for (r, n), v in sorted(results.items()):
        rows.append((r, n, v.maximum, -1, *v.word))
        if v.steps >= 0:
            rows.append((r, n, sum(v.slow[::2]), v.steps, *v.slow))
    verify(rows)
    gaps = ranges()
    # A successful descent of every hit above N gives the cycle cap N.
    grid = {(r, n): n if v.steps >= 0 else v.maximum
            for (r, n), v in results.items() if (r, n) in full}
    assert len(grid) == 37 and len(shorter) == 24
    heights = (78, 81, 120, 190, 220)
    bound = certificate(grid, heights, gaps)
    print(len(grid), "points, m >=", bound)
    reduced = {k: grid[k] for k in shorter}
    small_bound = certificate(reduced, (78, 120), gaps)
    print(len(reduced), "points and two heights, m >=", small_bound)
    del grid[5, 120]
    without = certificate(grid, heights, gaps, verbose=False)
    print("without cap at (5,120), m >=", without)
    assert bound == small_bound == 137 and without == 136


if __name__ == "__main__":
    main()
