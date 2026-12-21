"""Sharper uniform cutoff from a deeper inverse-tree certificate."""
from fractions import Fraction as F

from pathlib import Path
from runpy import run_path

check_certificates = run_path(str(Path(__file__).with_name('check_pressure.py')))['check_certificates']


def check():
    check_certificates([(16, 1, 92, 2170, 2929)], denominator=10000)
    s, d, h = F('.217'), F('.2929'), F(1, 20000)
    assert s+d < 1 and d*F('2.68') > 1-s
    assert s+F('1.99')*d+(1-s)*h == F('.79991015')
    assert s+F('1.99')*d == F('.799871')
    a, b = F('.468'), F('.168')
    e = (a*d-s*b)/(d-b)
    assert e == F(251553, 312250)
    assert F('2.009') < (a-s)/(d-b) < (1-a)/b < F('3.17')
    assert s+F('2.009')*d+(1-s)*h == F('.80547525') < e
    print('exponent', e, 'cutoffs', (a-s)/(d-b), (1-a)/b)


if __name__ == "__main__":
    check()
