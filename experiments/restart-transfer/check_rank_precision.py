"""Finite checks for RankPrecision. Does not test a probabilistic limit."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def exhaustive():
    total = 0
    for half in range(1,8):
        n = 2*half
        points = tuple(range(1-n,n,2))
        cap = sum(x for x in points if x>0)
        for word in product((0,1),repeat=n):
            mass = sum(word)
            errors = [n-mass]
            p = r = 0
            n0 = n1 = sum0 = sum1 = 0
            for x,bit in zip(points,word):
                errors.append(errors[-1]+2*bit-1)
                if bit:
                    p += n0*x-sum0
                    sum1 += x
                    n1 += 1
                else:
                    r += n1*x-sum1
                    sum0 += x
                    n0 += 1
            y = sum1
            assert errors[n] == mass
            assert errors[half] == sum(a != (x>0) for a,x in zip(word,points))
            assert abs(errors[half]-errors[0]) <= half
            assert all(errors[i]+errors[j] >= j-i for i in range(n) for j in range(i+1,n+1))
            assert all(abs(a-b) == 1 for a,b in zip(errors,errors[1:]))
            # Monotone target errors have disjoint sublevel events at this spacing.
            for d in (1,2):
                assert sum(e < d for e in errors[::3*d]) <= 1
                assert min(errors[::d]) <= min(errors)+d
            assert p-r == n*y
            assert cap-y == sum(abs(x) for x,a in zip(points,word) if a != (x>0))
            assert r <= max(n0,n1)*(cap-y)
            assert n*cap-p >= min(n0,n1)*(cap-y)
            total += 1
        # On this grid the pure-step deficit at a displacement of j ranks is j^2.
        for j in range(-half,half+1):
            assert cap-sum(points[half+j:]) == j*j
    return total


def integers():
    assert F(15849,10000) < F(84,53) and 2**84 < 3**53 and 3**200 < 2**317
    # Squared comparison constant is 1/(pi sqrt(mu)).
    a = F('3.14159')
    b = F('3.14160')
    low = 1-F(317,400)
    high = 1-F(42,53)
    assert F('.835')**4*b*b*high < 1 < F('.837')**4*a*a*low
    for n in range(2,512):
        # For a longer half-width sqrt(delta) and a mesh 2*delta at delta=1/n^2.
        unit = F(2,n*n)
        width = F(2*isqrt(n*n),n*n)
        assert width//unit == n


if __name__ == "__main__":
    integers()
    print('cutoff and strict-lead finite fields',exhaustive())
