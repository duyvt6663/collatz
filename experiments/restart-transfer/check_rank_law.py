"""Finite rank algebra and integer barrier checks. Does not test any limit."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def bounds():
    # Use 25/8 < pi < 22/7. See check_lead_extremes.py for the root bracket.
    assert 3**200 < 2**317
    assert 2*F(25, 8)*(1-F(317, 400)) > F('1.1')**2
    assert 1 <= 2*F(25, 8)*F('.4')**2
    u = F('.62258')
    integral = u-u**3/6+u**5/40-u**7/336
    assert integral**2 > (F('.5')-F('.268'))**2*2*F(22, 7)
    assert F('1.1')*F('.51')*F('.029')**2 > 4*F('.4')*F('.00029')
    assert F('.029')+F('.268')-F('.25') < F('.05')


def ranks():
    # Two ordered locations per cell. Exact zero sum substitutes for centering.
    size = 0
    for n in range(2, 10):
        support = [i**3 for i in range(2*n)]
        centered = [2*n*x-sum(support) for x in support]
        sums = [centered[2*i]+centered[2*i+1] for i in range(n)]
        for bits in product((0, 1), repeat=n):
            observed = [0, 0]
            prediction = [0, 0]
            for i, x in enumerate(centered):
                for j, y in enumerate(centered):
                    if bits[i//2] != bits[j//2]:
                        observed[bits[i//2]] += max(y-x, 0)
            for i, bit in enumerate(bits):
                for j in range(i+1, n):
                    if bit != bits[j]:
                        prediction[bit] += 2*(sums[j]-sums[i])
            assert observed == prediction
            assert observed[0]-observed[1] == 2*n*sum(
                s*b for s, b in zip(sums, bits))
            size += 1
    return size


def parity_record(a, K):
    h = isqrt(isqrt(K))
    x, odds, numerator, offset = a, 0, 1, 0
    first = 5*K+1
    for j in range(5*K+1):
        assert x*2**j == numerator*a+offset
        if 2**j >= 2**(K-h)*numerator:
            first = min(first, j)
        if x <= 2**h:
            assert first <= j
        if j < 5*K:
            if x % 2:
                odds += 1
                numerator *= 3
                offset = 3*offset+2**j
                x = (3*x+1)//2
            else:
                x //= 2
    assert 3**odds == numerator
    return first, a, int(100*odds > 251*K)


def experiment():
    total = 0
    for K in range(4, 14):
        L = 2**(K-K//2)
        for left in range(2**K, 2**(K+1), L):
            ordered = sorted(parity_record(a, K) for a in range(left, left+L))
            start = 3*L//4
            errors = sum(d != (i >= start) for i, (_, _, d) in enumerate(ordered))
            assert errors == sum(d for _, _, d in ordered[:start]) + sum(
                1-d for _, _, d in ordered[start:])
            total += L
    return total


if __name__ == "__main__":
    bounds()
    print(f"Checked the constants, {ranks()} rank patterns and {experiment()} parity records.")
