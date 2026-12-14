# W60 checks: three-band translation on the 57-letter start, the two-band scale-1/8 picture,
# the covering-arc barrier for rational rescalings (finite sample), the nine-step polynomial
# weights, and the mirror's cycle in the v variable.
import sys, math
from fractions import Fraction as F
from itertools import product
sys.path.insert(0, '.')
from own1_carries import lift, orbit
lam = F(9, 8)
U = 1757005233341168997617774376331015505287
v = U + 1; e = []
for _ in range(57): e.append(v % 8); v = 9 * v // 8
o = orbit(U + 1, e)
n = 57
E0 = sum(F(b, 9) * F(8, 9)**i for i, b in enumerate(e))
alpha = (U + 1) - E0
beta = alpha / 64
S = (0, 8, 57)
inband = all(any(((beta * lam**i - F(s, 64) + F(9, 17 * 64)) % 1) <= F(9, 17 * 64) for s in S) for i in range(56))
print('57-letter start: beta*lambda^i in the three bands for i<56 (v_56 mod 64 is outside S because letter 57 fails):', inband,
      ' residues mod 64 in S:', all(x % 64 in S for x in o[:56]))
two = all(((alpha / 8 * lam**i) % 1 >= F(16, 17)) or (F(1, 17) <= (alpha / 8 * lam**i) % 1 <= F(1, 9)) or (alpha / 8 * lam**i) % 1 == 0 for i in range(56))
print('two-band picture (scale 1/8) holds on the prefix:', two, ' 1/17+(1/9-1/17) =', F(1, 17) + F(1, 9) - F(1, 17), ' 1/9+1/17 =', F(1, 9) + F(1, 17))
print('three bands total length', 3 * F(9, 17 * 64), '=', float(3 * F(9, 17 * 64)))

def cover(points):
    p = sorted(x % 1 for x in points)
    gaps = [p[i + 1] - p[i] for i in range(len(p) - 1)] + [1 - p[-1] + p[0]]
    return 1 - max(gaps)
N = 18
words = [w for w in product((0, 1), repeat=N) if not any(a & b for a, b in zip(w, w[1:]))]
data = []
for w in words:
    R, _, _ = lift(w)
    err = sum(b * (8 / 9)**i for i, b in enumerate(w)) / 9
    data.append((R, err))
for t in (F(1), F(2), F(1, 8), F(3, 8), F(1, 64), F(5, 64), F(7, 512), F(1, 3), F(2, 7), F(5, 24), F(9, 8), F(8, 9)):
    b = t.denominator
    while b % 2 == 0: b //= 2
    pts = []
    for R, err in data:
        for k in range(b):                       # lifts R + k 8^N run through the odd denominator
            vv = R + k * 8**N
            if vv < 2: continue
            pts.append(float(t * (vv % (t.denominator * 8**N))) - float(t) * err)
    print('t = %-6s covering arc of {t a_N mod 1} over %d points: %.4f  (1/9 = %.4f)' % (t, len(pts), cover(pts), 1 / 9))
# nine-step polynomial: weights of R_i on the next nine digits
c = [-1, 0, -1, -3, 2, -1, -1, 3, -1, 1]; d = 9
P = sum(F(z) * lam**j for j, z in enumerate(c))
wts = [sum(c[j] * 9**(j - 1 - i) * 8**(d - j + i) for j in range(i + 1, d + 1)) for i in range(d)]
print('P(9/8) == 8^-9:', P == F(1, 8**9), ' weights of R_i:', wts, ' any negative:', any(x < 0 for x in wts))
# mirror: v = (7 - x')/2 for the 3n-1 shortcut orbit x'
def mirror_word(x, steps):
    par = []
    for _ in range(steps):
        par.append(x % 2); x = (3 * x - 1) // 2 if x % 2 else x // 2
    return ''.join(map(str, par))
for x in (7, 5):
    print('3n-1 start', x, 'parities', mirror_word(x, 12), '-> v =', (7 - x) // 2)
