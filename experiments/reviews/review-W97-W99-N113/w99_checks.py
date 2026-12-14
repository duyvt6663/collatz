"""Referee checks for W99.
(1) Sign test: in the 3n-1 mirror the cycle element 5 has every prefix multiplier 3^a/2^n > 1 and
    maximizes the odd count among all backward paths of the same length (n <= 45), although its
    orbit is periodic. So 'some seed has all prefix multipliers > 1 (and prefix-optimal)' does NOT
    imply escape for 3n-1; the converse step of W99 is exactly where the sign enters.
(2) For 3n+1, the trivial cycle and random converging starts fail the multiplier test quickly.
(3) Deficits d_i(N) to the endpoint x_N are nondecreasing in N (W99's monotonicity), for real starts.
(4) The tie family X = 9t+5 (independent recomputation by brute force over all backward paths).
(5) Size of the absolute constants in W99's counting lemma and of its finite W96 version."""
import math, random
from fractions import Fraction as Fr

def back_best(X, D, sign):
    """max odd count over all backward paths of each length 0..D ending at X; sign=+1 for 3n+1, -1 for 3n-1."""
    level = {X: 0}; best = [0]
    for _ in range(D):
        nxt = {}
        for x, c in level.items():
            if nxt.get(2 * x, -1) < c: nxt[2 * x] = c
            if (2 * x - sign) % 3 == 0:
                y = (2 * x - sign) // 3
                if y >= 1 and y % 2 == 1 and nxt.get(y, -1) < c + 1: nxt[y] = c + 1
        level = nxt; best.append(max(level.values()))
    return best

def Tm(x, sign): return (3 * x + sign) // 2 if x & 1 else x // 2

# (1) mirror cycle element 5
x, a, ok_mult, ok_opt = 5, 0, True, True
orbit = [5]
for n in range(1, 301):
    a += orbit[-1] & 1; orbit.append(Tm(orbit[-1], -1))
    if 3**a <= 2**n: ok_mult = False
for n in range(1, 46):
    best = back_best(orbit[n], n, -1)
    if best[n] != sum(v & 1 for v in orbit[:n]): ok_opt = False
print('(1) 3n-1, seed 5: orbit', orbit[:7], '| all prefix multipliers > 1 for n<=300:', ok_mult,
      '| prefix-optimal for n<=45:', ok_opt)
for w in (7, 10, 17):
    o = [w]; a = 0; firstfail = None
    for n in range(1, 301):
        a += o[-1] & 1; o.append(Tm(o[-1], -1))
        if 3**a <= 2**n and firstfail is None: firstfail = n
    print('    3n-1 seed', w, 'first n with multiplier <= 1:', firstfail)

# (1b) does the mirror 5-cycle also realize W99's first branch (every contiguous subpath optimal)?
allsub = True
for i in range(3):
    for L in range(1, 40):
        seg = orbit[i:i + L + 1]
        if back_best(seg[-1], L, -1)[L] != sum(v & 1 for v in seg[:-1]): allsub = False
print('    3n-1 cycle 5->7->10: every contiguous subpath (length <= 39, all three phases) optimal:', allsub)

# (2) 3n+1: trivial cycle and random starts
o = [1]; a = 0
for n in range(1, 10):
    a += o[-1] & 1; o.append(Tm(o[-1], 1))
    if 3**a < 2**n: print('(2) 3n+1 seed 1: multiplier first below one at n =', n); break
random.seed(5)
fails = []
for _ in range(2000):
    x = random.getrandbits(64) | 1; a = 0; y = x
    for n in range(1, 5000):
        a += y & 1; y = Tm(y, 1)
        if 3**a < 2**n: fails.append(n); break
print('    2000 random 64-bit starts: every one fails the multiplier test, by n <=', max(fails))

# (3) monotonicity of the deficit in the endpoint time
viol = 0; checked = 0
for _ in range(60):
    x0 = random.getrandbits(50) | 1
    xs = [x0]
    for _ in range(30): xs.append(Tm(xs[-1], 1))
    prev = None
    for Nn in range(1, 31):
        best = back_best(xs[Nn], Nn, 1)
        d = [best[Nn - i] - sum(v & 1 for v in xs[i:Nn]) for i in range(Nn)]
        if prev is not None:
            for i in range(len(prev)):
                checked += 1
                if d[i] < prev[i]: viol += 1
        prev = d
print('(3) deficit monotone in N: violations', viol, 'of', checked)

# (4) tie family
for t in list(range(0, 300)) + [2**90 + 17]:
    X = 9 * t + 5
    assert back_best(X, 5, 1) == [0, 1, 1, 1, 1, 2]
    # every depth-1 maximizer is 6t+3, a multiple of 3, whose ancestors are all even doublings
    assert (6 * t + 3) % 3 == 0 and Tm(6 * t + 3, 1) == X
print('(4) tie family X=9t+5: maxima 0,1,1,1,1,2 confirmed for 301 values of t')

# (5) constants
r1, r2, r3 = 3**0.6 / 2, 3 / 4, 3 / 2**1.6
C0 = sum(2 * (r1**k + r2**k + r3**k + 0.5**k) for k in range(1, 20000))
print(f'(5) shell ratios {r1:.4f} {r2:.4f} {r3:.5f}; eta = {1.6 - math.log2(3):.5f}; '
      f'sum bound C0 ~ {C0:.1f}, so C = exp(C0/3) ~ 10^{C0/3/math.log(10):.0f}')
B = 2075 * 2**60; N = 217976794617
k0 = math.floor(math.log2(B)) + 1
tail = sum(2 * (r1**k + r2**k + r3**k + 0.5**k) for k in range(k0, 20000))
print(f'    finite W96 version: sum 1/u_i over u_i >= B bounded by ~{tail:.1f}; '
      f'the trivial bound N/B = {N / B:.3e}; the budget needs sum 1/x_i > {8599451764.44 / B:.3e}')
