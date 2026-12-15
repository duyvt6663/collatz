"""Shared helpers for the independent checks (review of N171-N177). Pure Python, integer arithmetic."""
import math, random
from math import gcd

def step(x, k=3, c=1):
    """Shortcut map for kx+c: x/2 on even, (kx+c)/2 on odd. Works for any integer x."""
    return (k*x + c)//2 if x % 2 else x//2

def parity_word(x, L, k=3, c=1):
    w = []
    for _ in range(L):
        w.append(x & 1)
        x = step(x, k, c)
    return w, x

def compose(word, k=3, c=1):
    """Return (Z, D, X) with T^len(word)(u) = (Z u + D)/X for every u following word."""
    Z, D, X = 1, 0, 1
    for b in word:
        if b:
            Z, D = k*Z, k*D + c*X
        X *= 2
    return Z, D, X

def residue(word, k=3, c=1):
    """Unique x mod 2^L whose first L parities are 'word' (k odd). Bit-by-bit lifting."""
    x, A, Dv, j = 0, 1, 0, 0          # T^j(x) = (A x + Dv)/2^j for x = current lift
    for b in word:
        val = A*x + Dv                # divisible by 2^j
        assert val % (1 << j) == 0
        cur = (val >> j) & 1 if val >= 0 else ((val // (1 << j)) & 1)
        if cur != b:                  # flip bit j of x: changes T^j(x) by A (odd), i.e. flips parity
            x += 1 << j
        if b:
            A, Dv = k*A, k*Dv + c*(1 << j)
        j += 1
    return x

# ---- symbolic words ----
def fibonacci_word(L):
    a, b = '0', '01'
    while len(b) < L: a, b = b, b + a
    return [1 if ch == '0' else 0 for ch in b[:L]]   # code letter 0 -> 1 (frequency 1/phi)

def thue_morse(L):
    return [bin(i).count('1') & 1 for i in range(L)]

def period_doubling(L):
    return [ (((i+1) & -(i+1)).bit_length()-1) % 2 for i in range(L)]

def rudin_shapiro(L):
    return [ (bin(i & (i >> 1)).count('1')) & 1 for i in range(L)]

def mechanical(L, slope, rho=0.0):
    return [ math.floor((i+1)*slope + rho) - math.floor(i*slope + rho) for i in range(L)]

def factors(w, m):
    return len({tuple(w[i:i+m]) for i in range(len(w)-m+1)})
