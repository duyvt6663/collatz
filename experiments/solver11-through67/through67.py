"""Independent integer translation of the seven rank tests for M = 67."""
from collections import Counter
from itertools import accumulate
from pathlib import Path
import sys


# Scale, height slack and upper slope from Certificate51.
R = 10**18
EPS = 14331887572
G = 584962500721156182

# A/L and B/L bound log 2 and log 3 below. Add 1 to the numerator for the upper bounds.
L = 10**75
A = 693147180559945309417232121458176568075500134360255254120680009493393621969
B = 1098612288668109691395245236922525704647490557822749451734694333637494293218
# Inclusive K range, then the lower and upper Farey neighbors p/q, r/s.
ROWS = [
    (1, 190536, 176251, 111202, 125743, 79335),
    (190537, 10781273, 16785921, 10590737, 301994, 190537),
    (10781274, 118212939, 85137581, 53715833, 102225496, 64497107),
    (118212940, 397573378, 357638239, 225644606, 272500658, 171928773),
    (397573379, 6586818669, 9809721694, 6189245291, 630138897, 397573379),
    (6586818670, 72057431990, 103768467013, 65470613321, 10439860591, 6586818670),
    (72057431991, 99999999999999999, 9881527843552324, 6234549927241963, 157337933342942527, 99269183511505125),
]

# First 18 caps of Certificate51.
CAPS = [
    (2, 1344, 1352), (2, 2164, 2174), (2, 3485, 3494),
    (2, 5613, 5626), (2, 9040, 9054), (2, 14558, 14573),
    (2, 23446, 23458), (2, 37763, 37775), (2, 60821, 60836),
    (2, 97951, 97965), (2, 151960, 151978), (4, 74, 89),
    (4, 125, 144), (4, 203, 223), (4, 333, 354),
    (4, 38, 51), (4, 532, 554), (2, 843, 851),
]


def table(height, m, caps):
    """Compute raw bounds first. Take prefix maxima only after the last step."""
    sums = [0]
    heights = [R * height]
    for t in range(1, m + 1):
        candidates = [sums[-1] + max(0, heights[-1] // R)]
        candidates.extend(
            sums[t - r] + bound
            for r, bits, bound in caps
            if 1 <= r <= t and heights[t - r] <= R * bits
        )
        sums.append(min(candidates))
        heights.append(R * height - (R - EPS) * t + G * sums[-1])
    return list(accumulate(sums, max))


def test(m, caps, grid=(30, 36, 38, 65), verbose=True):
    """Check the many-rise ceiling, Farey coverage, log signs and rank sums."""
    j = 0
    for _ in range(m):
        j = 1000 + (65 * j + 40) // 41
    odd = (1175 + 16 * m) * ((j + 999) // 1000)
    assert 1 <= odd <= 10**17
    assert all(26 <= h <= 220 for h in grid)
    tables = [(height, table(height, m, caps)) for height in grid]
    passed = True
    cursor = 1
    for a, b, p, q, r, s in ROWS:
        assert a == cursor <= b < q + s and r * q - p * s == 1
        assert p * (A + 1) < q * B and r * A > s * (B + 1)
        cursor = b + 1
        ranks = []
        for j in range(1, m + 1):
            h = 26
            for height, f in tables:
                if f[m - j + 1] + (j - 1) * f[m // 2] < a:
                    h = height
            ranks.append(h)
        left = sum(2**(220 - h) for h in ranks) * L
        right = (r * A - s * (B + 1)) * 2**220
        if verbose:
            print(a, b, sorted(Counter(ranks).items()), left <= right, round(left / right, 9))
        passed &= left <= right
    assert cursor == 10**17
    return passed


def check_inputs(folder):
    """Check the handoff from both enumeration passes and replay their witnesses."""
    expected = [30, 35, 38, 41, 45, 49, 55, 60, 62, 63, 65]
    runs = {}
    for line in (folder / 'scan30.txt').read_text().splitlines():
        r, n, bound, x, ties = map(int, line.split())
        assert 0 < x < 2**n and x % 2 and ties > 0
        assert odd_steps(x, r) == bound
        if n == 30:
            runs[r] = bound
    assert [runs[i] for i in range(1, 12)] == expected
    assert runs[24] == 101
    values = list(map(int, (folder / 'eleven.txt').read_text().split()))
    assert values == [4047531309, 1858217681, 72, 37204553343, 1]
    assert odd_steps(values[3], 11) == values[2]


def odd_steps(x, r):
    total = 0
    for _ in range(r):
        while x % 2:
            total += 1
            x = (3*x+1)//2
        while x % 2 == 0:
            x //= 2
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check_inputs(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent)
    values = CAPS + [(24, 30, 101), (11, 36, 72)]
    assert test(67, values)
    assert test(67, values[:-1]+[(11, 36, 78)], verbose=False)
    assert not test(67, values[:-1]+[(11, 36, 79)], verbose=False)
    assert all(not test(67, values[:i]+values[i+1:], verbose=False)
               for i in range(len(values)))
