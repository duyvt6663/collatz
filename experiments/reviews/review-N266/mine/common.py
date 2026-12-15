"""Shared helpers for the N266 referee checks (independent of the author's code).

Band test (closed factor W, default 3): interval [s,e] of states passes if some A>0, rho>0 give
    A rho^j <= y_j <= W A rho^j   for s <= j <= e.
Optionally the N266 half-open form  A rho^j <= y_j < W A rho^j + 1/2  (upper='half').
Feasible iff  max_{i<j} (ln u_j - ln y_i - ln W)/(j-i)  <=  min_{i<j} (ln y_j - ln u_i + ln W)/(j-i)
where u = y (closed) or y - 1/2 (half-open, then the upper inequality is strict).
Floats decide unless the margin is below 1e-11; then exact integer powers decide.
"""
import math
from fractions import Fraction as Fr

def orbit(x, steps=None, mult=3, add=1, stop_at=None):
    y = [x]
    while True:
        t = y[-1]
        if stop_at is not None and t in stop_at and len(y) > 1: break
        if steps is not None and len(y) - 1 >= steps: break
        y.append((mult*t + add)//2 if t % 2 else t//2)
    return y

def flog(v):
    return math.log(v) if not isinstance(v, Fr) else math.log(v.numerator) - math.log(v.denominator)

class Band:
    def __init__(self, y, W=3, upper='closed'):
        self.y = y; self.W = W; self.upper = upper
        self.ly = [math.log(v) for v in y]
        if upper == 'half':
            self.uy = [Fr(2*v - 1, 2) for v in y]
            self.lu = [flog(u) for u in self.uy]
        else:
            self.uy = y; self.lu = self.ly
        self.lW = math.log(W)
        self.exact = 0

    def feasible(self, s, e):
        if e - s < 1: return True
        ly, lu, lW = self.ly, self.lu, self.lW
        lo = -1e300; hi = 1e300
        for j in range(s + 1, e + 1):
            lyj, luj = ly[j], lu[j]
            for i in range(s, j):
                d = j - i
                a = (luj - ly[i] - lW) / d      # rho^d >= u_j / (W y_i)
                b = (lyj - lu[i] + lW) / d      # rho^d <= W y_j / u_i
                if a > lo: lo = a
                if b < hi: hi = b
                if hi - lo < -1e-9: return False
        if hi - lo > 1e-11: return True
        # near tie: decide exactly among all near-extreme pairs
        y, uy, W = self.y, self.uy, self.W
        lows = []; highs = []
        for j in range(s + 1, e + 1):
            for i in range(s, j):
                d = j - i
                if (lu[j] - ly[i] - lW) / d > lo - 1e-10: lows.append((Fr(uy[j]) / (W * Fr(y[i])), d))
                if (ly[j] - lu[i] + lW) / d < hi + 1e-10: highs.append((W * Fr(y[j]) / Fr(uy[i]), d))
        self.exact += 1
        strict = (self.upper == 'half')
        for (a, d1) in lows:
            for (b, d2) in highs:
                lhs, rhs = a ** d2, b ** d1          # need a^(1/d1) <= b^(1/d2)
                if lhs > rhs or (strict and lhs == rhs): return False
        return True

    def best_lengths(self):
        """best[i] = max length e-s of a feasible [s,e] containing i (within the sample)."""
        n = len(self.y) - 1
        best = [0] * (n + 1)
        e = 0
        for s in range(n + 1):
            if e < s: e = s
            while e < n and self.feasible(s, e + 1): e += 1
            L = e - s
            for i in range(s, e + 1):
                if L > best[i]: best[i] = L
        return best

def factor_ok(bits, C):
    """True if the word has at most C*k distinct factors of every length 1 <= k <= len."""
    L = len(bits)
    s = ''.join(map(str, bits))
    for k in range(1, L + 1):
        if C * k >= L - k + 1: return True   # trivially satisfied from here on
        if len({s[i:i+k] for i in range(L - k + 1)}) > C * k: return False
    return True

def complexity_best(bits, C):
    """best[i] (dates) = max length of an interval [s,e] (bits s..e-1) with C-linear complexity containing i."""
    n = len(bits)
    best = [0] * (n + 1)
    e = 0
    for s in range(n + 1):
        if e < s: e = s
        while e < n and factor_ok(bits[s:e+1], C): e += 1
        L = e - s
        for i in range(s, e + 1):
            if L > best[i]: best[i] = L
    return best

def heights(y):
    return [math.log2(v + 1) for v in y]
