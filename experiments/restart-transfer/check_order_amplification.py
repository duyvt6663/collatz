"""Exact finite tests for ordering, launch offsets and clock-gap identities.

The tests use actual shortcut iterates. They do not test permanent failure.
"""
from fractions import Fraction
from math import isqrt
from random import Random


# Compare both conventions for the first entry at a dyadic threshold.
HEIGHTS = (256, 64, 16, 4)
WEIGHTS = tuple(Fraction(1, isqrt(h)) for h in HEIGHTS)


def trace(x, tag, offset):
    """At t record y, a, b with 2**t * y == 3**a * x + b."""
    y = 3**tag * x + offset
    path = []
    scale = 1
    for _ in range(8192):
        path.append((y, tag, offset))
        if y < 1 << HEIGHTS[-1]:
            return path
        if y % 2:
            tag += 1
            offset = 3*offset + scale
            y = (3*y + 1)//2
        else:
            y //= 2
        scale *= 2
    raise AssertionError("sample missed final floor by the test deadline")


def times(path, strict):
    dates = []
    t = 0
    for h in HEIGHTS:
        cap = (1 << h) - int(strict)
        while path[t][0] > cap:
            t += 1
        y = path[t][0]
        assert t and path[t-1][0] == 2*y and y <= cap < 2*y
        dates.append(t)
    return dates


def clocks(low, high):
    # Test every terminal level, including chains with either delay sign.
    gaps = [v-u for u, v in zip(low, high)]
    changes = [(b-a)-(d-c) for a, b, c, d in
               zip(low, low[1:], high, high[1:])]
    for k in range(1, len(gaps)):
        weighted = Fraction(0)
        for i in range(k):
            assert gaps[i]-gaps[k] == sum(changes[i:k])
            weighted += WEIGHTS[i]*(gaps[i]-gaps[k])
        assert weighted == sum(sum(WEIGHTS[:i+1])*changes[i] for i in range(k))
        assert sum(WEIGHTS[:k]) < 2*WEIGHTS[k-1]
    return gaps


def ordered(x, low, high, u, v):
    if not all(a < b for a, b in zip(u, v)):
        return False
    # Check the entire intervening time range, including excursions.
    if not all(high[t][0] > 2*low[t][0] and high[t][1] > low[t][1]
               for t in range(u[0], u[-1]+1)):
        return False
    for t, later in zip(u, v):
        a, i, b = low[t]
        z, k, d = high[t]
        assert (a << t) == 3**i*x + b
        assert (z << t) == 3**k*x + d
        # At launch the tag gap is k-i. Compute c from the offsets alone.
        mul = 3**(k-i)
        c, rem = divmod(d-mul*b, 1 << t)
        assert rem == 0 and z == mul*a + c
        # Independently advance the reconstructed rival to its own entry.
        y = mul*a + c
        for _ in range(later-t):
            y = (3*y+1)//2 if y % 2 else y//2
        assert y == high[later][0]
    return True


def verify(g, offset, n):
    rng = Random(5091)
    forward = reverse = varying = ties = 0
    for _ in range(n):
        x = (1 << 320) + rng.getrandbits(320)
        a, b = trace(x, 0, 0), trace(x, g, offset)
        for strict in (False, True):
            u, v = times(a, strict), times(b, strict)
            gaps = clocks(u, v)
            varying += len(set(gaps)) > 1
            ties += 0 in gaps
            forward += ordered(x, a, b, u, v)
            reverse += ordered(x, b, a, v, u)
    assert 0 < varying <= 2*n and 0 < ties < 2*n
    assert forward + reverse > 0
    print((g, offset), 2*n, "entry schedules,", varying, "variable gaps,",
          ties, "with ties,", forward, "forward and", reverse, "reverse ordered")
    return forward, reverse


if __name__ == "__main__":
    assert __debug__ and all(isqrt(h)**2 == h for h in HEIGHTS)
    assert verify(9, -1, 96)[0] > 0
    assert min(verify(1, 2, 384)) > 0
