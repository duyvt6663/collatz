"""Exact arithmetic for cycles.md. No orbit data or floating point required."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache

P, Q = 217976794617, 137528045312
UNIT = 2**60


def ln_bounds(x):
    """Use ln x = 2 atanh((x-1)/(x+1)), geometric majorant for the tail."""
    t = F(x-1, x+1)
    n = 70
    lower = 2*sum(t**j / j for j in range(1, 2*n, 2))
    return lower, lower + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


@lru_cache(None)
def loss(r, h):
    return (16*Q*(2**h-1)) // ((Q+r)*2**h)


@lru_cache(None)
def window_deficit(length, target):
    """Upper bound the total shortfall for windows starting at height zero."""
    cuts = sorted({(-i*P) % Q for i in range(length+1)}) + [Q]
    total = 0
    for z, w in zip(cuts, cuts[1:]):
        paths = {(0, 0): 1}
        turns = 0
        for i in range(1, length+1):
            prev = turns
            turns, phase = divmod(i*P + z, Q)
            increment = turns - prev
            nxt = defaultdict(int)
            for (height, cost), count in paths.items():
                # The actual exponent is height + increment - j >= 1.
                for j in range(height + increment):
                    new_cost = cost + loss(phase + w-z, j)
                    if new_cost >= target:
                        break  # cost is nondecreasing in j
                    nxt[j, new_cost] += count
            paths = nxt
        width = F(44247*UNIT*(7*(w-z)+50), 5*Q)
        for (height, cost), count in paths.items():
            stride = 2**(turns-height+1)
            total += count*(target-cost)*(1+width//stride)
    return total


def certificate():
    if not __debug__:
        raise RuntimeError("Run without -O so that certificate checks execute")
    l2, u2 = ln_bounds(2)
    l3, u3 = ln_bounds(3)
    assert u2 < F(7, 10)

    def bracket(a, b, p, q, cutoff):
        assert p*b - a*q == 1
        assert a*u2 < b*l3 and p*l2 > q*u3
        # For K < b+q any ratio strictly above p/q is too large.
        assert (F(p, q) + F(1, q*(b+q)))*l2 - u3 > F(1, 3*cutoff*UNIT)
        # At K >= b+q, the period is at least a+p.
        assert (a+p-1)*u2 < (b+q)*l3
        return a+p, b+q

    p0, q0 = 114208327604, 72057431991
    assert bracket(103768467013, 65470613321, p0, q0, 2048) == (P, Q)
    assert q0 < 137500000000 < Q < 2*q0
    # The crude strip alone admits this ratio, even with the exact log cap.
    t = F(1, 3*2048*UNIT)
    assert F(p0, q0)*u2-l3 < t-t*t/2

    period, limit = bracket(1193652440098, 753110839881, P, Q, 28955)
    assert 6*Q < limit < 7*Q
    delta_lo, delta_hi = P*l2-Q*u3, P*u2-Q*l3
    raw = Q / (3*delta_lo*UNIT)
    assert raw < 44247
    assert 2*Q*12*delta_hi < 10  # interval widening in units of 1/Q
    length, target = 44, 70
    deficit = window_deficit(length, target)
    loss_min = (target-F(deficit, Q))/(16*length+4*target)
    assert loss_min > F(6695, 100000)
    mean_max = (1/(2*l2) + F(1, Q) - loss_min)/(1-12*delta_hi)
    assert raw*mean_max < 28955
    return P, period


if __name__ == "__main__":
    print("Shortcut period bounds, subject to hypotheses in cycles.md:", certificate())
    print("44-step deficit bound:", window_deficit(44, 70))
