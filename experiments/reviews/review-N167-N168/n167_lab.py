# Independent finite tests of N167's reductions.
# There are no known escaping 3x+1 orbits, so the reductions are run on the 5x+1 shortcut map
# (T(x) = (5x+1)/2 on odd x), where many orbits appear to escape, with oracles truncated at a horizon.
# Identity and inequality checks are run on 3x+1, the 3x-1 mirror and 5x+1.
import random
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 200
random.seed(20261214)

def T(x, m, c): return x//2 if x % 2 == 0 else (m*x + c)//2
def orbit(x, m, c, n):
    out = [x]
    for _ in range(n): x = T(x, m, c); out.append(x)
    return out
def P(x, m, c, n):
    A = 0
    for _ in range(n): A += x & 1; x = T(x, m, c)
    return F(m**A, 2**n)
def hprod(x, m, c, n):   # finite corrected height x * prod (1 + c/(m u)) over odd inputs u in first n steps
    h = F(x); y = x
    for _ in range(n):
        if y & 1: h *= 1 + F(c, m*y)
        y = T(y, m, c)
    return h

# A. exact identity h_n(T^i x) = P_i(x) h_{i+n}(x) on three maps
cnt = 0
for (m, c) in ((3, 1), (3, -1), (5, 1)):
    for _ in range(300):
        x = random.randint(1, 10**6); i = random.randint(0, 25); n = random.randint(0, 25)
        xi = orbit(x, m, c, i)[-1]
        assert hprod(xi, m, c, n) == P(x, m, c, i) * hprod(x, m, c, i + n); cnt += 1
print('A identity h_n(T^i x) = P_i(x) h_{i+n}(x): passed', cnt)

# B. "every later state is at least its multiplier times x": true for +1 maps, reversed for the mirror
viol = {}
for (m, c) in ((3, 1), (5, 1), (3, -1)):
    v = 0; tot = 0
    for _ in range(2000):
        x = random.randint(1, 10**8); j = random.randint(1, 40)
        y = orbit(x, m, c, j)[-1]; p = P(x, m, c, j)
        tot += 1
        if not (y >= p * x): v += 1
        if c == -1: assert y <= p * x
    viol[(m, c)] = (v, tot)
print('B T^j(x) >= P_j(x) x violations (map: violations/trials):', viol)

# lab seeds for 5x+1: orbits that do not repeat within LEN steps and end huge
LEN = 4000; HOR = 1500
seeds = []
for x in range(3, 4000, 2):
    o = orbit(x, 5, 1, LEN)
    if len(set(o)) == len(o) and o[-1] > 10**150: seeds.append(x)
    if len(seeds) >= 40: break
print('lab seeds (5x+1, no repeat in', LEN, 'steps):', len(seeds), seeds[:10])

def Gh(x, hor=HOR):   # truncated growth test: P_n(x) > 1 for 0 < n <= hor  (via exponent counts)
    A = 0
    for n in range(1, hor + 1):
        A += x & 1; x = T(x, 5, 1)
        if 5**A <= 2**n: return False
    return True

def Hdec(x, n=LEN):   # high-precision corrected height, tail beyond n steps is negligible (states > 10^150)
    h = Decimal(x); y = x
    for _ in range(n):
        if y & 1: h *= 1 + Decimal(1) / (5*y)
        y = T(y, 5, 1)
    return h

stats = dict(runs=0, one_two_ok=0, i_le_i0=0, three_two_exact=0, four_two_ok=0, two_one_agree=0, Gfalse=0)
for w in seeds:
    o = orbit(w, 5, 1, LEN - HOR - 10)
    Hw = Hdec(w)
    # D. 2 => 1 : a prefix with P_i <= 1 ends at a state <= H(w); with Y >= H(w) only dates < M need checking
    Pi = [P(w, 5, 1, i) for i in range(0, 400)]
    for i in range(1, 400):
        if Pi[i] <= 1: assert o[i] <= Hw
    Y0 = int(Hw) + 1
    M0 = max([i for i, x in enumerate(o) if x <= Y0], default=-1) + 1
    G_via_M = all(Pi[i] > 1 for i in range(1, M0)) if M0 < 400 else None
    assert G_via_M is not None
    if G_via_M == Gh(w): stats['two_one_agree'] += 1
    if not Gh(w): stats['Gfalse'] += 1
    for _ in range(8):
        stats['runs'] += 1
        Y = random.choice(o[:300])
        last = max([i for i, x in enumerate(o) if x <= Y], default=-1)
        # C. 1 => 2 : first state > Y with G; all later states > Y
        i = next(i for i, x in enumerate(o) if x > Y and Gh(x))
        if all(x > Y for x in o[i:]): stats['one_two_ok'] += 1
        # minimizing date after the last low visit: argmin of P_j(w) over j > last (H(x_j) = P_j(w) H(w))
        cand = range(last + 1, len(o) - 1)
        pj = {}; A = 0; y = w
        for j in range(0, len(o)):
            pj[j] = (A, j); A += y & 1; y = T(y, 5, 1)
        i0 = min(cand, key=lambda j: F(5**pj[j][0], 2**pj[j][1]))
        assert o[i0] > Y and Gh(o[i0])
        if i <= i0: stats['i_le_i0'] += 1
        # E. 3 => 2 : membership for each b <= Y, M = one past the last retained date (exact last low visit + 1)
        idx = {x: k for k, x in enumerate(o)}
        dates = [idx[b] for b in range(1, Y + 1) if b in idx] if Y < 10**5 else [k for k, x in enumerate(o) if x <= Y]
        M3 = max(dates, default=-1) + 1
        if M3 == last + 1: stats['three_two_exact'] += 1
        # F. 4 => 2 : U >= H(w) with error < w/(6Y); find n with U < H_n (1 + 1/(5Y))   (5x+1 analogue of 1/(3Y))
        U = Hw + Decimal(w) / (12 * Y)
        h = Decimal(w); n = 0; y = w
        while not (U < h * (1 + Decimal(1) / (5 * Y))):
            if y & 1: h *= 1 + Decimal(1) / (5 * y)
            y = T(y, 5, 1); n += 1
        if all(x > Y for x in o[n:]) and n >= last + 1: stats['four_two_ok'] += 1
print('C-F 5x+1 lab:', stats)

# G. where the sign enters: on the 3x-1 mirror every cycle passes the growth test G (lap multiplier > 1),
# while on 3x+1 a positive cycle has lap multiplier < 1 (W99's converse "G implies escape").
for start in (1, 5, 17):
    cyc = [start]; x = T(start, 3, -1)
    while x != start: cyc.append(x); x = T(x, 3, -1)
    L = len(cyc); lap = P(start, 3, -1, L)
    prefixes_ok = all(P(start, 3, -1, n) > 1 for n in range(1, 3*L + 1))
    print('mirror cycle', cyc, 'length', L, 'lap multiplier', lap, '> 1:', lap > 1, '; every prefix > 1 for 3 laps:', prefixes_ok)
cyc = [1, 2]; print('3x+1 cycle (1,2): lap multiplier', P(1, 3, 1, 2), '< 1:', P(1, 3, 1, 2) < 1)
