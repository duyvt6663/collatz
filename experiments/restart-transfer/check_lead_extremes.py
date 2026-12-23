"""Rational checks for LeadExtremes.md. No simulation of the limit laws."""
from fractions import Fraction as F
from itertools import product
from math import factorial


def alternating(term, n=12):
    # Callers supply a decreasing positive sequence, beginning at index zero.
    assert n % 2 == 0
    lower = sum((-1)**k * term(k) for k in range(n))
    return lower, lower+term(n)


def atan(x):
    return alternating(lambda k: x**(2*k+1)/(2*k+1))


def log_integer(n):
    # log n = 2 atanh((n-1)/(n+1)). Bound the positive tail geometrically.
    r, count = F(n-1, n+1), 24
    lower = 2*sum(r**(2*k+1)/(2*k+1) for k in range(count))
    return lower, lower+2*r**(2*count+1)/((2*count+1)*(1-r*r))


def gaussian(x):
    # exp(-x^2/2) and its integral from zero to x, before normalization.
    assert 0 < x < 1

    def term(k):
        return (x*x/2)**k/factorial(k)

    return alternating(term), alternating(lambda k: x*term(k)/(2*k+1))


def brackets():
    # Machin's formula.
    l, h = atan(F(1, 5))
    u, v = atan(F(1, 239))
    pi_lo, pi_hi = 16*l-4*v, 16*h-4*u
    a, b = log_integer(2)
    c, d = log_integer(3)
    mu_lo, mu_hi = 1-d/(2*a), 1-c/(2*b)
    assert 3 < pi_lo < pi_hi < 4 and 0 < mu_lo < mu_hi < 1

    def evaluate(a, b):
        (el, eh), (il, ih) = gaussian(F(a))
        (fl, fh), (jl, jh) = gaussian(F(b))
        # z, x, Y are positive. Enclose their squares to avoid rounding.
        assert el > fh
        assert ih**2 < 2*pi_lo*F('.245')**2  # .255 < m < .5
        return (((il+jl)**2/(2*pi_hi), (ih+jh)**2/(2*pi_lo)),
                (4*mu_lo*(el-fh)**2/pi_hi, 4*mu_hi*(eh-fl)**2/pi_lo),
                (mu_lo*el**2, mu_hi*eh**2))

    z, x, y = evaluate('.62260', '.69597')
    assert F('.49')**2 < z[0] <= z[1] < F('.51')**2
    assert F('.01')**2 < x[0] <= x[1] < F('.02')**2
    assert y[0] > F('.37528')**2
    z, x, y = evaluate('.62258', '.69598')
    assert z[1] < F('.49')**2 and x[0] > F('.02')**2
    assert y[1] < F('.37529')**2
    assert F('.37528') > F(3, 8)
    z, _, _ = evaluate('.62260', '.69')
    assert z[1] < F('.49')**2
    assert F('.69')/(F('.69')+F('.62260')) > F('.51')


def check_ordered_measure():
    # Uniform centered measure with D=1 and n points. Use unnormalized
    # sums, so pair counts have one extra factor of n.
    points = tuple(range(-4, 5))
    n = len(points)
    u, v = F(3, 2), F(-5, 2)
    k = -v/(u-v)
    optimal = sum(x for x in points if x > u)
    reference_score = -sum(x for x in points if v < x < u)
    count = 0
    for colors in product('cgh', repeat=n):
        c = [x for x, label in zip(points, colors) if label == 'c']
        h = [x for x, label in zip(points, colors) if label == 'h']
        g = [x for x, label in zip(points, colors) if label == 'g']
        if len(g) < 4 or -sum(g) > reference_score:
            continue
        count += 1
        y = sum(c)
        p = sum(max(t-x, 0) for t in c for x in g+h)
        r = sum(max(t-x, 0) for t in g+h for x in c)
        a = (sum(max(u-x, 0) for x in c)
             + sum(max(x-u, 0) for x in g+h))
        b = (sum(max(v-x, 0) for x in g+c)
             + sum(max(x-v, 0) for x in h))
        assert a == optimal-y+u*(len(c)-3)
        assert b == optimal-y-sum(g)-reference_score-v*(len(h)-2)
        assert p-r == n*y
        assert r <= n*(k*a+(1-k)*b) <= n*(optimal-y)
        assert p <= n*optimal
        if p == n*optimal:
            assert colors == tuple('hhggggccc')
    assert count > 0
    return count


if __name__ == '__main__':
    brackets()
    checks = check_ordered_measure()
    print(f"Certified .37528 < M < .37529 and checked {checks} colorings.")
