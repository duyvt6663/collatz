"""Rational bounds for the first-crossing proof and small parity checks."""
from fractions import Fraction as F
from math import factorial


def check():
    alpha = F(15849, 10000)
    assert 2**alpha.numerator < 3**alpha.denominator < 4**alpha.denominator
    assert sum(F('.694')**i / factorial(i) for i in range(7)) > 2
    heights = [F(n, 10000) for n in [10000, 7180, 5059, 3479, 2318, 1478]]
    savings = []
    for h, g in zip(heights, heights[1:]):
        assert 0 < 2*g < alpha*h
        savings.append(h*(1-2*g/(alpha*h))**2 / F('1.388'))
    tail = F('3.17') - sum(heights[:-1])
    assert tail == F('.3664')
    h = heights[-1]
    savings.append(F('.8')*(h-F(1, 20000)) - F('.303')*tail)
    assert savings[-1] == F('.0071808')
    assert h-F(1, 20000) > min(savings) > F('.00635') > 1-F('.9937')
    for d in range(1, 15):
        seen = set()
        for x in range(1, 2**d+1):
            u, mask = x, 0
            for _ in range(d):
                mask = 2*mask + u%2
                u = (3*u+1)//2 if u%2 else u//2
            assert mask not in seen
            seen.add(mask)
            assert (u << d) >= 3**bin(mask).count('1') * x
    print("Crossing savings exceed 0.00635 in all six cases")


if __name__ == '__main__':
    check()
