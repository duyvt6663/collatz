"""PeakComparison. Test the marked inversion and the numerical envelope exactly."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
from runpy import run_path

code = run_path(str(Path(__file__).with_name('strict_score.py')))
words = code['words']
step = code['step']
gap = code['gap_mass']


def exponential(z):
    """Rational lower and upper bounds for exp(z) on [-1,1]."""
    assert abs(z) <= 1
    if z < 0:
        u, v = exponential(-z)
        return 1/v, 1/u
    a = p = F(1)
    for j in range(1, 21):
        a *= z/j
        p += a
    return p, p + 2*a*z/21


def envelope():
    signs = []
    for x in (F(77324, 100000), F(77325, 100000)):
        u, v = exponential(x-x*x/2)
        a, b = exponential(-x*x/4)
        lo, hi = (1-(1-x)*v)/(1-a), (1-(1-x)*u)/(1-b)
        u, v = exponential(x-x*x/4)
        dl, dh = 2*(2-x)*u, 2*(2-x)*v
        assert lo <= hi and dl <= dh
        assert 4 < lo and dh < F(45782, 10000)
        assert F(45781134, 10**7) < lo < F(45781135, 10**7)
        signs.append((dl > hi, dh < lo))
    assert signs == [(True, False), (False, True)]


def phase(a, q):
    """floor(q log_3(a))/q by integer powers."""
    power = a**q
    p = 0
    while power < 1:
        power *= 3
        p -= 1
    while power >= 3:
        power /= 3
        p += 1
    return F(p, q)


def psi(x):
    x = abs(x)
    if x <= F(1, 2):
        return F(3, 4)-x*x
    return max(F(0), F(3, 2)-x)**2/2


@lru_cache(maxsize=None)
def cell(t, u):
    if t < 0:
        return F(0)
    i = u.numerator//u.denominator
    return sum((psi(u-k)*comb(t, k) for k in range(max(0, i-1), min(i+3, t+1))),
               F(0))/(1 << t)


def test_initial_halvings():
    count = 0
    for q in range(40):
        for k in range(q+3):
            v = sum(gap(k, q-a)/(1 << a) for a in range(q+1))
            assert v == F(comb(q, k), 1 << q)
            count += 1
    return count


@lru_cache(maxsize=None)
def atom(Q, A):
    # A includes the coordinate of the prefix. In each subtracted
    # convolution term the same coordinate is retained and l increases by 1.
    terms = sum(cell(Q-a, A-1)/(1 << a) for a in range(1, Q+1))
    val = cell(Q, A)-terms
    assert val == psi(A)/(1 << Q)
    return val


def marked_paths(n, j, scale):
    """Compute (5) at 4. This small test checks every inverse word."""
    X = F(2**n, 3**(n//2))
    end = n+j
    exact = restricted = F(0)
    paths = exempt = entered = 0
    for b, t, v in words(4, 2*end, total=end):
        Q = end-t
        coord = F(v*3**b, 2**t)
        assert 0 < coord <= 4
        argument = F(2**j)*coord*F(3)**(n//2-b)
        assert argument == (v << Q)/X
        term = atom(Q, phase(argument, scale))/v
        exact += term
        if v % 3 or 6309*t >= 10000*b:
            restricted += term
        else:
            exempt += 1
        paths += 1
        entered += term > 0
    return exact, restricted, paths, exempt, entered


def forward(n, j, scale):
    X = F(2**n, 3**(n//2))
    acc = F(0)
    hits = 0
    for x in range(1, 8*X//1+1):
        y = x
        for _ in range(n+j):
            y = step(y)
        if y == 4:
            w = psi(phase(x/X, scale))/x
            acc += w
            hits += w > 0
    return acc, hits


def comparison():
    count = paths = exempt = hits = discarded = 0
    for n in (2, 4, 6, 8, 10, 12):
        m = 0
        while 4**(m+1) <= 3**(m+1+isqrt(n)):
            m += 1
        for j in sorted({0, 1, 2, m-1, m}):
            if n+j > 26:
                continue
            # Use small exact mesh sizes in this replay.
            for scale in (3, 20):
                computed, limited, v, e, h = marked_paths(n, j, scale)
                target, true_hits = forward(n, j, scale)
                assert computed == target and h == true_hits
                assert 0 <= limited <= target
                discarded += limited < target
                count += 1
                paths += v
                exempt += e
                hits += h
    assert hits and exempt and discarded
    return count, paths, exempt, hits, discarded


if __name__ == '__main__':
    envelope()
    print("Derivative ratio crossing and rational bound verified")
    print("Initial halving sums", test_initial_halvings())
    print("Observations / prefix terms / exempt / positive / altered", *comparison())
