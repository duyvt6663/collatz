"""Referee: check W87's count E of 'exceptional' parity words (81-step windows whose largest/smallest state is <= 4).
For a window from x_0 with odd count a_j, Y_j = x_0 3^{a_j}/2^j satisfies d x_j <= Y_j <= x_j, so a window with
max/min <= 4 has max_j Y_j / min_j Y_j <= 4/d.  We count, exactly and independently of W87's phase-vector argument,
all parity words of length k whose Y-profile has max/min <= 4/d (memoised DFS on relative lattice positions).
This count is an upper bound on exceptional words; W87's E must be >= it.  For k <= 20 we also enumerate all
2^k words directly, and test with real integers that max/min <= 4 implies the Y-condition."""
from fractions import Fraction as F
from functools import lru_cache
import sys, random
B = 2075 << 60

def R(t):
    while t < 1: t *= 3
    while t >= 3: t /= 3
    return t

def E(k, ratio=4):
    d = 1 - F(k, 3*B); bound = F(ratio)/d
    return sum(2**sum(1 for j in range(k+1) if j != t and 3*R(F(2)**(t-j)) <= bound) for t in range(k+1))

def count_dfs(k, ratio=4):
    d = 1 - F(k, 3*B); c = F(ratio)/d
    # positions are (j, a) with value 3^a/2^j; keep min and max as offsets relative to current position
    def val(da, dj):  # 3^da / 2^dj
        return F(3**da, 1) / F(2)**dj if da >= 0 else F(1, 3**(-da)) / F(2)**dj
    @lru_cache(None)
    def go(rem, mn, mx):
        # mn, mx: (da, dj) of min and max relative to current point, i.e. value(min)/value(cur) = 3^da/2^dj
        if rem == 0: return 1
        tot = 0
        for odd in (0, 1):
            # new point: a' = a + odd, j' = j + 1 ; relative offsets shift by (-odd, -1)
            nmn = (mn[0] - odd, mn[1] - 1); nmx = (mx[0] - odd, mx[1] - 1)
            vmn, vmx = val(*nmn), val(*nmx)
            if vmn > 1: nmn, vmn = (0, 0), F(1)
            if vmx < 1: nmx, vmx = (0, 0), F(1)
            if vmx / vmn <= c: tot += go(rem - 1, nmn, nmx)
        return tot
    return go(k, (0, 0), (0, 0))

def count_brute(k, ratio=4):
    d = 1 - F(k, 3*B); c = F(ratio)/d
    n = 0
    for w in range(2**k):
        a = 0; vals = [F(1)]
        for j in range(k):
            a += (w >> j) & 1
            vals.append(F(3**a, 2**(j+1)))
        if max(vals)/min(vals) <= c: n += 1
    return n

for k in (8, 12, 16, 20):
    print("k", k, "E", E(k), "words(dfs)", count_dfs(k), "words(brute)", count_brute(k))
for k in (40, 60, 81):
    print("k", k, "E", E(k), "words(dfs)", count_dfs(k))
# real integers: windows with max/min <= 4 have Y-ratio <= 4/d (states >= B)
random.seed(2)
viol = hits = 0
for _ in range(200000):
    x = random.randrange(B, 2**81)
    xs = [x]
    for _ in range(81): x = x//2 if x % 2 == 0 else (3*x+1)//2; xs.append(x)
    if max(xs) <= 4*min(xs):
        hits += 1
print("random starts in [B,2^81): 200000, windows with ratio<=4:", hits)
