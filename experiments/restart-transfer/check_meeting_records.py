"""Exact interpolation, record rotation and signed index checks for MeetingRecords."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def psi(x):
    x = abs(x)
    if x <= F(1, 2):
        return F(3, 4)-x*x
    return max(F(0), F(3, 2)-x)**2/2


def moments():
    n = 0
    for q in range(1, 55):
        for p in range(-q, 2*q+1):
            x = F(p, q)
            weights = [(F(i)-x, psi(x-i)) for i in range(-3, 5)]
            assert sum(w for y, w in weights) == 1
            assert sum(y*w for y, w in weights) == 0
            assert sum(y*y*w for y, w in weights) == F(1, 4)
            n += 1
    # A linear interpolation would leave a phase-dependent second moment.
    assert F(0)*(1-F(0)) != F(1, 2)*(1-F(1, 2))
    return n


def rotations():
    # A pair (s,j) represents s-j*log_2(3), ordered by positive rational ratios.
    # Repeated words are kept with full multiplicity among the rotations.
    count = 0
    for t in range(1, 13):
        for word in product((0, 1), repeat=t):
            a = sum(word)
            si = sj = 0
            for left in range(t):
                u, v = t, a
                k = 0
                for i in range(1, t+1):
                    k += word[(left+i-1) % t]
                    if (3**v << i) < (3**k << u):
                        u, v = i, k
                if 2**u > 3**v:
                    si += u
                    sj += v
            assert (si, sj) == ((t, a) if 2**t > 3**a else (0, 0))
            count += 1
    return count


def cells():
    n = 0
    for width in range(2, 22, 2):
        X = F(2**width, 3**(width//2))
        Q = 32
        for t in range(1, width+1):
            for a in range(t+1):
                scale = X*F(3**a, (2**t)*Q)
                for y in range(1, 81):
                    image = F(y*2**t, 3**a)
                    r = Q*image//X
                    assert r*scale <= y < (r+1)*scale
                    assert (r-1)*scale <= y and image == y*X/(Q*scale)
                    if Q//8 <= r < 8*Q:
                        assert 1 <= F(y, 1)/(r*scale) < 1+F(1, r)
                        n += 1
    return n


def by_parts():
    count = 0
    for x in range(1, 150):
        y = x
        values = [x]
        for _ in range(96):
            y = (3*y+1)//2 if y % 2 else y//2
            values.append(y)
        for center in (0, 10, 48, 73, 96):
            weights = [max(0, 20-abs(i-center))**2 for i in range(96)]
            first = Counter()
            second = Counter()
            for i, w in enumerate(weights):
                first[values[i+1]] += w
                first[values[i]] -= w
            for i, y in enumerate(values):
                second[y] += (weights[i-1] if i else 0)-(weights[i] if i < 96 else 0)
            assert first == second and sum(first.values()) == 0
            count += 1
    return count


if __name__ == "__main__":
    print("Spline phases, exact rotation words, aligned cells, signed sums",
          moments(), rotations(), cells(), by_parts())
