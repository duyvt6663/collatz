"""Additional univariate inequalities for the one-sided time restriction."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

check_certificates = run_path(str(Path(__file__).with_name('check_pressure.py')))['check_certificates']


def check():
    # Reuse Clock.md on the part from 0 to 0.730. Both functions are affine.
    for q in [F(0), F('.730')]:
        assert q + (q-F('.8001'))/F('1.03') < (4*q-F('.89'))/3
    assert 2**15849 < 3**10000 < 2**15850
    assert F(4, 3) - F(1000, 1585) < F(211, 300)
    assert 4+F(30000, 15849) < F('8.51')*F('.693')
    assert sum(F(2, k*3**k) for k in range(1, 10, 2)) > F('.693')
    # endpoints in thousandths, paired with ternary depth
    groups = [(11, [750, 766]), (12, [780, 795, 805]), (13, [815]),
              (14, [821, 827, 833, 840, 846, 849, 852, 856]),
              (15, [862, 867, 870, 873, 875, 877, 879, 880, 881]),
              (16, [886, 890])]
    a, rows = 730, 0
    cases = []
    for k, ends in groups:
        for b in ends:
            assert a < b
            s = 4*b-890-(211*(b-a)+99)//100
            cases.append((k, 0, 55, s, 3*b-s))
            rows += 2*3**k
            a = b
    assert a == 890
    check_certificates(cases, denominator=3000)
    print(len(cases), 'further intervals,', rows, 'lifted unit inequalities')


if __name__ == '__main__':
    check()
