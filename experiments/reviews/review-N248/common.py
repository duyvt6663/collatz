"""Shared helpers for the independent N248 check (independent referee, 14 Dec 2026).
Written from the definitions in N248/W176, not from the author's code.
sign=+1: shortcut map odd y -> (3y+1)/2 (Collatz); sign=-1: odd y -> (3y-1)/2 (3n-1 mirror)."""
from fractions import Fraction

def ceil_theta(i):
    # smallest s with 3^s >= 2^i, i.e. ceil(i*log_3 2), exact
    s = (i * 63093) // 100000          # a lower estimate, then correct exactly
    while 3**s < 2**i: s += 1
    while s > 0 and 3**(s-1) >= 2**i: s -= 1
    return s

def admissible(p, r):
    # |log_3 2 - p/r| < 1/r^2  <=>  3^(p r - 1) < 2^(r^2) < 3^(p r + 1)
    return 3**(p*r-1) < 2**(r*r) < 3**(p*r+1)

def first_h(r):
    # first h in [r^2, r^2+r) with 1+1/r <= q <= 1+5/r, q = 3^ceil(h theta)/2^h
    for h in range(r*r, r*r+r):
        S = ceil_theta(h)
        if (r+1)*2**h <= r*3**S <= (r+5)*2**h:
            return h
    return None

def step(y, sign):
    return (3*y + sign)//2 if y % 2 else y//2

def segment(h, sign=1, mult=8):
    """Balanced word of length h (bits ceil((i+1)theta)-ceil(i theta)) repeated twice;
    x = mult*h*2^(2h) + u with u the unique residue mod 2^(2h) giving that word.
    Residue found by solving the 2-adic congruence 2^(2h) | 3^k x + c directly."""
    S = [ceil_theta(i) for i in range(h+1)]
    bits = [S[i+1]-S[i] for i in range(h)] * 2
    k = sum(bits); D = 1 << (2*h)
    # after the word, 2^(2h) y_(2h) = 3^k x + c with c = sum over odd dates j of sign*3^(#odd after j)*2^j
    c = 0; after = 0
    for j in reversed(range(2*h)):
        if bits[j]:
            c += sign * 3**after * 2**j; after += 1
    u = (-c * pow(3**k, -1, D)) % D
    x = mult*h*D + u
    y = [x]
    for b in bits:
        assert y[-1] % 2 == b, "parity word not realised"
        y.append(step(y[-1], sign))
    assert 2**(2*h)*y[-1] == 3**k*x + c
    return S, bits, x, y

def hits_of_line(points, s, b):
    # exact: number of points with |v - (s u + b)| <= 1/2
    return sum(1 for u, v in points if abs(v - s*u - b) <= Fraction(1, 2))
