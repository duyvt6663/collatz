"""Check constants and the sharp common scale in Threshold.md. Python 3.10+."""
import os
import sys
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path


def orbit(p):
    n = a = 0
    while p != 1:
        assert n < 10000
        n += 1
        a += p % 2
        p = (3*p+1)//2 if p % 2 else p//2
    return n, a, 2*a-n


def constants():
    # Bounds on alpha and the rounding losses.
    assert 2**158496 < 3**100000 < 2**158497
    assert 2**124 > 3**78  # d_+ is positive
    assert F(2**124, 3**78)*F(999, 1000) > F('1.29')
    assert 2**71 > (F(8, 3)*F(1000, 999))**50
    # 2^(1.42-d_-) < 2, where d_- = 76*alpha - 120.
    assert 2**6021 < 3**3800
    assert F(10, 9)*F(16, 15)**256 < 2**24
    assert F(16, 15)**10 < 2
    assert F(4, 3)**10 < 2**5
    # Cost on the trit interval. y=1/x in the text.
    assert F(23, 32)-F(11, 8)**2*F(9, 28) == F(199, 1792)
    assert F(697, 1792)*(1+F(1, 2**16))**2 + F(1, 2**16) < F('.39')
    assert F('.39')*F(3, 4) < F('.30')
    # Rational upper bounds in the three C22 cases.
    D = F('2.445')
    assert F('.70711')**2 > F(1, 2) and 128*F('.08838')**2 < 1
    assert F(3, 4)**2*(1-F('.08838')) < D**2*(1-F('.70711'))**2
    assert D**6 < 5*F('1.92')**6
    assert F('1.334')**3 < F(19, 8) and F('1.633')**2 < 2*F('1.334')
    assert F('.75')/F('1.334')**2 + D/F('1.633') < F('1.92')
    assert F('1.2599')**3 < 2 and F('1.122')**2 < F('1.2599')
    assert F(21, 16)/F('1.2599')**2 + D/(2*F('1.122')) < F('1.92')
    assert F('.39')*F('1.92') < F('.75')
    assert max(orbit(p)[1] for p in range(1, 512, 2)) == 52
    assert max(orbit(p)[2] for p in range(1, 327, 2)) == 12
    assert orbit(327)[2] == 13
    err = F('1.001')*F(8, 3)**2*(F(1, 1024)+256*F(3, 4)**(2*(74*26-52)))
    assert err < F('.007')
    for r, p in ((F('1.29'), 29), (F('1.21'), 327)):
        width = min(F(27, 32)*r-1, F(1, 8))
        assert (width-F('.0141'))*(F('.999')/2)**2 > F(1, 2*p)
    print("Constants, small orbits and both first-access margins passed")


def score_table(table_bits=26, block=14):
    # Each row comes from all odd starts below a power of two.
    source = Path(__file__).resolve().with_name("scores.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "scores"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        f"-DBLOCK={block}", f"-DTABLE_BITS={table_bits}",
                        "-Wall", "-Wextra", str(source), "-o", str(program)], check=True)
        lines = subprocess.check_output([str(program)], text=True).splitlines()
    assert len(lines) == table_bits-2
    for i, line in enumerate(lines[:-2], 5):
        x, u, low, v, high = map(int, line.split())
        assert x == 2**i and 0 < u < x and 0 < v < x
        assert orbit(u)[2] == low and orbit(v)[2] == high
        if i <= 15:
            small = [orbit(p)[2] for p in range(1, x, 2)]
            assert (min(small), max(small)) == (low, high)
    assert lines[-1].startswith("boundary ")
    p, b, u, low, v, high = map(int, lines[-1].split()[1:])
    assert (p, b, u, low, v, high) == (670617279, 124, 357913941, -28, 63728127, 122)
    assert orbit(u)[2] == low and orbit(v)[2] == high
    assert orbit(p) == (616, 370, 124)
    print("Table bits, block length, odd starts checked:", table_bits, block, (p+1)//2)
    print("Extrema below boundary and witnesses:", low, u, high, v)
    print("Next score and start:", b, p)
    return low, high


def radius(m, j, b):
    # Exact upper envelope before multiplying by (U-1)/U.
    assert (j+b) % 2 == 0
    return F(2**(j-32*m), 3**((j+b)//2))


def common_scale(low, high):
    m = 260
    assert radius(m-1, 156*(m-1), high) < 1
    dates = []
    for b in range(low, high+1):
        # All scores are tested, including ones that might not occur.
        first = 152*m+b % 2
        last = 156*m-b % 2
        target = F('1.21') if b == high else F('1.29')
        assert radius(m, first, b) <= 2
        assert radius(m, last, b)*F('.999') >= target
        r = radius(m, last, b)
        # Choose a date before sampling any shift or choosing d.
        j = last
        while r > 2:
            r *= F(3, 4)
            j -= 2
        assert first <= j <= last and r == radius(m, j, b)
        assert r*F('.999') >= target
        dates.append(j)
    # The new record has an ordinary certificate at 264, with lag five at 265.
    b = 124
    assert radius(263, 156*263, b) < 1
    r = radius(264, 156*264, b)
    assert F("1.13") <= F(".999")*r and r < F(32, 27)
    assert (F(".13")-F(".0071"))*(F(".999")/2)**2 > F(1, 58)
    assert F("1.29") <= F(".999")*radius(265, 156*265, b) < F("1.99")
    print("Boundary start: minimum 264 ordinary and 265 with lag five")
    print("Scale 259 and below excluded by score", high)
    print("Scale 260 passes all", len(dates), "scores. Date range:", min(dates), max(dates))


if __name__ == "__main__":
    constants()
    scores = score_table()
    if "--cross" in sys.argv:
        assert scores == score_table(24, 11)
    common_scale(*scores)
