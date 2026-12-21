"""Check the inverse-path inequalities of Clock.md. No third-party packages."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

BETA = F(8001, 10000)
C0, C1 = F(203, 100), F(16, 5)
D = 1 << 44
R = 1 << 170
J = 64

# Left, right and subdivision size in ten-thousandths of q.
# The last two fields are k for the period 3^k and candidate search rounds.
GRID = [
    (400, 3000, 200, 7, 50),
    (3000, 4200, 100, 8, 50),
    (4200, 4800, 50, 9, 55),
    (4800, 5100, 25, 10, 50),
    (5100, 5400, 12, 11, 45),
    (5400, 6000, 18, 13, 42),
    (6000, 6300, 20, 13, 50),
    (6300, 6800, 26, 12, 55),
    (6800, 7300, 40, 10, 55),
    (7300, 8001, 80, 10, 60),
    (8001, 9400, 100, 11, 70),
    (9400, 10500, 100, 12, 65),
    (10500, 16000, 180, 13, 65),
    (16000, 17000, 150, 13, 65),
    (17000, 19000, 110, 12, 78),
    (19000, 22000, 140, 12, 79),
    (22000, 28000, 170, 11, 85),
    (28000, 31000, 220, 11, 90),
    (31000, 40000, 260, 10, 90),
    (40000, 60000, 460, 10, 90),
]


def roots(base):
    x = R * base
    for _ in range(64):
        x = isqrt(R * x)
        yield x


ROOTS = {b: tuple(roots(b)) for b in (2, 3)}


def power(base, exponent):
    """Lower bound for R * base**exponent, via the first 64 fractional bits."""
    k, r = divmod(exponent.numerator, exponent.denominator)
    out = R * base**k if k >= 0 else R // base**(-k)
    for t in ROOTS[base]:
        digit, r = divmod(2*r, exponent.denominator)
        if digit:
            out = out*t // R
    return out


@lru_cache(None)
def coefficients(i):
    q = F(i, 10000)
    s = q + (q - BETA) / ((C0 if q <= BETA else C1) - 1)
    z = power(3, s)
    x = power(2, -q)
    row = []
    for _ in range(J):
        z = z*x // R
        row.append(z)
    return row


def minimum(a, b):
    assert 0 <= a < b <= 60000 and not a < 8001 < b
    return list(map(min, coefficients(a), coefficients(b)))


def case(a, b, k, rounds):
    # The ratio is used only to search for weights.
    ratio = power(2, F(-2*b, 10000))*D // R
    line = [k, rounds, ratio]
    for j, x in enumerate(minimum(a, b), 1):
        # Additional binary places for small coefficients.
        shift = 0 if j <= 4 else max(0, min(110, 170 - x.bit_length()))
        mantissa = x*D*(1 << shift) // R
        assert 0 <= mantissa <= 1 << 56
        line.extend([mantissa, shift])
    return ' '.join(map(str, line))


def check():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    # The constant vector at q near zero, restricted to inward edges.
    row = minimum(0, 400)
    for v in (1, 2, 4, 5, 7, 8):
        assert sum(row[j-1] for j in range(6, 18) if (v << j) % 9 in (4, 7)) > R
    # At q=6, the steering edges are independently checked in clock.cpp.
    s = 6 + (6 - BETA)/(C1 - 1)
    assert power(3, s)*power(2, -6*F(11, 5)) > R*R
    last = 400
    lines, intervals = [], []
    rows = 0
    for a, b, step, k, rounds in GRID:
        assert a == last and step > 0
        for lo in range(a, b, step):
            hi = min(lo+step, b)
            assert lo == last
            lines.append(case(lo, hi, k, rounds))
            intervals.append((lo, hi))
            rows += 2 * 3**k
            last = hi
    assert last == 60000
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'clock'
        source = Path(__file__).resolve().with_name('clock.cpp')
        run(['c++', '-O3', '-std=c++17', str(source), '-o', str(exe)], check=True)
        result = run([str(exe)], input='\n'.join(lines)+'\n', text=True,
                     stdout=-1, check=True).stdout.splitlines()
    assert len(result) == len(lines)
    for answer, interval in zip(result, intervals):
        assert answer == '1', interval
    print('Both boundary controls checked.')
    print(len(lines), 'intervals on [0.04, 6],', rows, 'lifted rows checked.')


if __name__ == '__main__':
    check()
