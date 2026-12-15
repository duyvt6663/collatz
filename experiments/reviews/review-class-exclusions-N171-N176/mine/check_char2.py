"""Decisive test with a REAL divergent orbit: the Matthews-Leigh map on F_2[x] (polynomials as Python ints,
bit i = coefficient of x^i).  U(f) = f/x if f(0)=0, ((1+x)^2 f + 1)/x if f(0)=1.  (Definition as quoted in
rStation forum paper 198, fourier_wren, 22 Nov 2026; divergence of the orbit of 1+x+x^3 is due to Matthews-Leigh.)
Checks: (1) the parity word equals prod_n 1^(3*2^n+1) (01)^(2^n-1) 0 and the degree tends to infinity;
(2) its factor complexity is linear; (3) aligned blocks of length 2^h use a BOUNDED dictionary (the char-2 analogue
of N171's hypothesis holds on an escaping orbit) and the 2-kernel is finite (the word is 2-automatic);
(4) the S-unit equation over F_2(x) with S = {x, 1+x} has infinitely many nondegenerate solutions
(x^(2^j) + (1+x)^(2^j) = 1), so the step 'W algebraically independent' of N171, which cites the S-unit theorem over Q,
has no characteristic-2 analogue.  This locates where the arithmetic (characteristic 0) enters the chain."""
from common import factors

def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r

SQ = mul(0b11, 0b11)          # (1+x)^2 = 1 + x^2
def U(f):
    if f & 1:
        g = mul(f, SQ) ^ 1
        assert g & 1 == 0
        return g >> 1
    return f >> 1

def closed(L):
    w, n = [], 0
    while len(w) < L:
        w += [1]*(3*2**n + 1) + [0, 1]*(2**n - 1) + [0]
        n += 1
    return w[:L]

L = 81915
f = 0b1011                    # 1 + x + x^3
w, degs = [], []
for t in range(L):
    w.append(f & 1); degs.append(f.bit_length()-1)
    f = U(f)
assert w == closed(L)
print(f"(1) parity word of 1+x+x^3 matches the closed form on {L} letters; degree at step {L}: {f.bit_length()-1}; "
      f"degree at 5(2^n-1): {[degs[5*(2**n-1)] for n in range(1, 13)]}")
ratios = [factors(w[:20000], l)/l for l in (10, 50, 100, 200, 300)]
print("(2) p(L)/L on the first 20000 letters, L = 10, 50, 100, 200, 300:", [round(r, 3) for r in ratios])
for h in range(3, 11):
    B = 2**h
    blocks = {tuple(w[i:i+B]) for i in range(0, L - B + 1, B)}
    tail = {tuple(w[i:i+B]) for i in range(2**(h+3), L - B + 1, B)}
    print(f"(3) block length 2^{h:2d}: distinct aligned blocks in the whole prefix = {len(blocks):3d}, after position 2^{h+3}: {len(tail):3d}")
# 2-kernel on a window: sequences t -> w[2^k t + r], first 600 terms (needs 2^k*600 + r < L)
ker = set()
for k in range(0, 7):
    for r in range(2**k):
        ker.add(tuple(w[2**k*t + r] for t in range(600)))
print(f"(3) distinct 2-kernel sequences (k <= 6, 600 terms each): {len(ker)} out of {2**7 - 1} generated")
one = 1
for j in range(0, 12):
    X = 1 << (2**j); Y = 1
    for _ in range(2**j): Y = mul(Y, 0b11)
    assert X ^ Y == one
for n in range(0, 6):
    X = 1 << (6*2**n); Y = 1
    for _ in range(6*2**n): Y = mul(Y, 0b11)
    lhs = 1 ^ X ^ Y; cube = mul(mul(lhs, lhs), lhs)
    assert cube == mul(X, Y)
print("(4) x^(2^j) + (1+x)^(2^j) = 1 for j <= 11 and (1+X+Y)^3 = XY for X = x^(6*2^n), Y = (1+x)^(6*2^n), n <= 5: verified")
