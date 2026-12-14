# Mirror (3n-1) correspondence for the W57/W59 family: v = (7 - x')/2.
# A negative representative v = R_n - 8^n of any legal word is a positive 3n-1 start x'
# that follows the same triples (A=110, B=101); the in-family 3n-1 cycle is v = 0 (B forever)
# and v = 1 (A forever), both with alpha = 0. For a fixed negative v the initial carry
# at large widths is -1 (8-adic digits eventually 7), not 0.
import random, sys
sys.path.insert(0, '.')
from own1_carries import lift, orbit
from fractions import Fraction as F
def T3m1(x): return (3 * x - 1) // 2 if x % 2 else x // 2
rng = random.Random(5)
for n in (30, 120):
    e = []
    while len(e) < n: e.append(rng.randrange(2) if not (e and e[-1]) else 0)
    R, h, _ = lift(e); v = R - 8**n
    x = 7 - 2 * v
    par = []
    for _ in range(3 * n): par.append(x % 2); x = T3m1(x)
    want = ''.join('110' if b else '101' for b in e)
    print('n=%d negative start v=R_n-8^n, 3n-1 start x\'=%d digits: parities follow the word: %s' % (n, 7 - 2 * v, ''.join(map(str, par)) == want) if n == 30 else
          'n=%d 3n-1 start with %d digits follows the word: %s' % (n, len(str(7 - 2 * v)), ''.join(map(str, par)) == want))
for v0 in (0, 1):
    e = [1 if v0 == 1 else 0] * 10
    E0 = sum(F(b, 9) * F(8, 9)**i for i, b in enumerate(e + [e[0]] * 200))
    print('v=%d word %s..., alpha = v - E_0 ~ %.2e (3n-1 start %d)' % (v0, 'A' if v0 else 'B', float(v0 - E0), 7 - 2 * v0))
# carries for a fixed negative start at widths with 8^d > 2|v|: c_{0,d} = -1
v = -12352
d = 8
M = 8**d
w = (9 * v - (v % 8)) // 8
print('example v=%d: (v mod 8 =%d); width %d initial carry = %d' % (v, v % 8, d, (8 * (w % M) - 9 * (v % M) + v % 8) // M))
