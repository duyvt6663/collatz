"""Generate and certify inverse-tree inequalities using integer arithmetic."""
from fractions import Fraction
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

D = 1 << 30
J = 64
# modulus exponent, upper flag, search iterations, s and d in thousandths
CASES = [(10, 1, 52, 0, 416), (14, 0, 50, 547, 132), (15, 0, 64, 875, 5),
         (14, 1, 72, 200, 303), (15, 0, 68, 468, 168)]


def coefficient(s, cost, upper, denominator=1000):
    """Round 2^30 3^(s/denominator) 2^(-cost/denominator) outward as required."""
    l, r = 0, 2*D
    target = D**denominator * 3**s
    while l+1 < r:
        a = (l+r)//2
        if (a**denominator << cost) <= target:
            l = a
        else:
            r = a
    assert (l**denominator << cost) <= target < (r**denominator << cost)
    return r if upper else l


def check_certificates(cases, denominator=1000):
    assert __debug__
    directory = Path(__file__).resolve().parent
    lines = []
    for k, upper, rounds, s, d in cases:
        c = [coefficient(s, j*(s+d), upper, denominator) for j in range(1, J+1)]
        if upper:
            # 3^s < 2, 2^(-(s+d)) < 3/4, 2^(-65(s+d)) < 2^-27.
            assert 3**s < 2**denominator
            assert 4**denominator < 3**denominator << (s+d)
            assert 65*(s+d) > 27*denominator
            assert 2*4*D < 200*(1 << 27)
        ratio = coefficient(0, 2*(s+d), 0, denominator)
        lines.append(' '.join(map(str, [k, upper, rounds, ratio]+c)))
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'pressure'
        run(['c++', '-O3', '-std=c++17', str(directory/'pressure.cpp'), '-o', str(exe)], check=True)
        res = run([str(exe)], text=True, input='\n'.join(lines)+'\n', capture_output=True)
        print(res.stdout, end='')
        if res.returncode:
            print(res.stderr)
            res.check_returncode()
        assert len(res.stdout.splitlines()) == len(cases)


def check():
    check_certificates(CASES)
    for i, A, B, target in [
            (1, '2.02', '3.44', Fraction(46447, 57000)),
            (2, '2.26', '26', Fraction(2113, 2384)),
            (4, '1.985', '3.17', Fraction(9017, 11250))]:
        _, _, _, s, d = CASES[i]
        if i in (1, 2):
            assert Fraction(s*416, 416-d) > {1: 801, 2: 885}[i]
        exponent = Fraction(s*303-200*d, 1000*(303-d))
        left, right = Fraction(s-200, 303-d), Fraction(1000-s, d)
        assert exponent == target
        assert Fraction(A) < left < right < Fraction(B)
        print('exponent', exponent, 'cutoffs', left, right)


if __name__ == "__main__":
    check()
