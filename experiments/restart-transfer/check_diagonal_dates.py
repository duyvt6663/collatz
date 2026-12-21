"""Exact finite checks only. The progression and asymptotic estimates are not tested."""
from fractions import Fraction
from math import comb


def advance(x, steps):
    ones = 0
    for _ in range(steps):
        ones += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    return x, ones


def miss(x, date):
    return int(date < 0 or advance(x, date)[0] > 2)


def contrast(values, b):
    size = len(values) >> b
    return [Fraction(sum(values[i:i+size//2])-sum(values[i+size//2:i+size]), size)
            for i in range(0, len(values), size)]


def check_schedule(H, D):
    # Unrestricted siblings give an exact telescope before progression comparison.
    levels, edges = {}, {}
    for j in range(2, H+1):
        starts = range(2**j, 2**(j+1))
        levels[j] = [miss(a, D+j) for a in starts]
        edges[j] = [v-miss(3*a+2, D+j) for a, v in zip(starts, levels[j])]
        if j >= 2*D:
            rare = sum(comb(j, k) for k in range(j+1) if 3**k <= 2**(D+1))
            assert sum(map(abs, edges[j])) <= 2*rare
            for arm in (starts, (3*a+2 for a in starts)):
                for x in arm:
                    state, k = advance(x, j)
                    assert state >= 3**k
                    if not miss(state, D):
                        assert 3**k <= 2**(D+1)
        elif j < H:
            assert D+j+26 <= 3*D+26
    energy = 0
    for b in range(1, H//2+1):
        initial = contrast(levels[2*b], b)
        for end in {H, min(H, max(2*b, 2*D))}:
            total = contrast(levels[end], b)
            for j in range(2*b, end):
                total = [a+v/2 for a, v in zip(total, contrast(edges[j], b))]
            assert total == initial
        energy += sum(x*x for x in contrast(levels[H], b))/2**b
    assert energy <= Fraction(levels[H].count(0), 2**H)


def check_clocks():
    # floor(c*l) is the largest r with (4/3)^r <= 4^l.
    shift = {}
    for l in range(1, 81):
        r = 0
        while 4**(r+1) <= 4**l * 3**(r+1):
            r += 1
        shift[l] = r-l
    for D in range(321):
        windows = (2, 4, 16, 64)
        count = sum(shift[K] <= D for K in windows)
        assert count == sum(4**(D+1) > 3**(D+K+1) for K in windows)
        for hit in (0, 1, 20, 100, 301):
            bits = [int(hit > D-s) for s in shift.values()]
            assert bits == sorted(bits)
    for j in range(36, 513):
        assert 3**(j//3+1) > 2**(j//2+1)


if __name__ == "__main__":
    check_clocks()
    for D in (0, 1, 2, 4, 5, 6, 17, 43):
        check_schedule(11, D)
    # Illustrative single-window sizes, exhausting every D in [N,2N].
    for N in (2, 3):
        for D in range(N, 2*N+1):
            assert D <= (4*N)//2 and D+4*N+26 <= 6*N+26
            check_schedule(4*N, D)
    print("Verified 15 schedules, full and truncated telescopes, and 321 window clocks.")
