"""Recompute all finite inequalities independently using only integer arithmetic."""
from fractions import Fraction
from math import gcd


def step(x):
    return x // 2 if x % 2 == 0 else (3*x+1) // 2


def descent(n):
    y = n
    for j in range(1, 136):
        y = step(y)
        if y < n:
            return j, y
    raise AssertionError(n)


def height(t):
    j = 0
    for _ in range(t):
        j = 1000 + (65*j + 40)//41
    return (j + 999)//1000


def cap(t):
    return (1175 + 16*t)*height(t)


def run():
    assert 3**41 < 2**65
    assert (height(13), cap(13)) == (682, 943206)
    assert 2*10**306 * (2*1176)**14 < 2**1175
    assert 65**14 < 2*64**14
    print("Scaled growth and exponential induction constants passed.")
    print("Minima, H(t), strict odd-step cap")
    for t in range(1, 15):
        assert t <= height(t) <= 2**t-1
        print(t, height(t), cap(t))
    # The Lean certificate includes 36000 and 36001 as two surplus inputs.
    stops = [(descent(n)[0], n) for n in range(2, 36002)]
    worst = max(j for j, _ in stops)
    print("Strict descent for each start 2..36001.")
    print("Longest first descent:", worst, "at", [n for j, n in stops if j == worst])
    assert worst == 135
    u = 1
    best = None
    near14 = []
    for k in range(1, 20000):
        u *= 3
        d = u.bit_length()
        top = 1 << d
        gap = top-u
        assert top//2 <= u < top
        m = max(36000, (1 << (k//682))-1)
        assert 13*top <= gap*m
        if best is None or gap*m*best[1] < best[0]*13*top:
            best = (gap*m, 13*top, k, d, m)
        if k >= 14 and d >= k+14 and gap*max(36007, (1 << (k//1082))-1) < 14*top:
            near14.append((k, d))
    left, right, k, d, m = best
    print("All 19,999 inequalities passed. Tightest K, D, minimum floor:", k, d, m)
    print("Smallest left/right ratio (rounded):", round(float(Fraction(left, right)), 10))
    assert (k, d, m) == (10281, 16295, 36000)
    p, q, a, b = 301994, 190537, 16000000, 15500000
    assert gcd(p, q) == 1 and 2*q <= a and 2*cap(13) <= b
    x, y = 2**p, 3**q
    assert a*y+x < a*x and b*x < (b+1)*y
    assert (1 << (20000//682))-1 > 13*a
    print("Rational comparison and long-range threshold passed.")
    assert near14[0] == (10281, 16295)
    assert descent(36007) == (39, 18500)
    x, y = 2**16295, 3**10281
    assert 3000*y+x < 3000*x and 2650*x < 2651*y
    assert 36007 < 14*2650 and (x-y)*36007 < 14*x
    assert 2**10281 <= 36008**height(14) and 10281 < cap(14)
    print("At 14 minima a numerical candidate survives. 36007 first drops at step 39 to 18500.")
    # Check actual very long initial rises without evaluating powers at the candidate K.
    for a in range(16, 21):
        m = (1 << a)*3**((1 << a)-a)-1
        assert m%4 == 3 and m%3 == 2
        y = m
        for _ in range(a):
            z = step(y)
            assert y < z
            y = z
        for _ in range(a):
            assert y%2 == 0
            y = step(y)
        assert y < m
    print("Long-prefix examples from 16 to 20 initial rises passed.")
    print("All checks passed. Universal statements are proved in Lean.")


if __name__ == "__main__":
    run()
