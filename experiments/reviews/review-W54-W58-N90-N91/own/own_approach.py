"""Reviewer's check of W57's 'approach' claims for W = A^4 B^9 A^2 B^2 (3n+1).
After q copies of A: a rival t = (z+5)/2^(q+1) - 1 reaches y = (x+3)/2 in 2q odd steps (saving q+1 steps).
After q copies of B: for q >= 6 no path into y of at most 3q steps has multiplier > (9/8)^q / 2 (needed to beat
the reference through the 50-step suffix).  We search all inverse paths into y exhaustively (any positive start).
"""
from fractions import Fraction
from own_shortcut import DIG, step, realise
W = 'AAAA' + 'B'*9 + 'AABB'
def run(z, n):
    for _ in range(n): z = step(z, 1)
    return z
def best_into(y, L, target):
    """any inverse path into y of length 1..L with multiplier 3^b/2^m > target?"""
    stack = [(y, 0, 0)]; found = None
    while stack:
        v, m, b = stack.pop()
        if m and Fraction(3**b, 2**m) > target: return (v, m, b)
        if m == L: continue
        stack.append((2*v, m+1, b))
        if (2*v - 1) % 3 == 0:
            u = (2*v - 1)//3
            if u > 0 and u & 1: stack.append((u, m+1, b+1))
    return None
lam = Fraction(9, 8)
for q in range(1, 11):
    for letter in 'AB':
        w = letter*q + W
        bits = ''.join(DIG[c] for c in w)
        for h in (0, 1):
            z = realise(bits, 1, h)
            x = run(z, 3*q); y = (x + 3)//2
            assert run(y, 50) == run(x, 51)
            if letter == 'A':
                t = ((z + 5) >> (q + 1)) - 1
                assert 0 < t < z and run(t, 2*q) == y
                res = 'A: rival t reaches y in 2q odd steps, saves %d steps' % (q + 1)
            else:
                r = best_into(y, 3*q, lam**q / 2)
                res = 'B: stronger approach into y within 3q steps: %s' % (r,)
            if h == 0: print('q=%d' % q, res, flush=True)
            elif letter == 'B': assert (r is None) == (best_into(y, 3*q, lam**q/2) is None)
