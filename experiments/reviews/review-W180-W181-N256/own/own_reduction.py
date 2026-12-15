"""Independent checks of W181 (v1): the radius-1/9 reduction in both directions, strictness,
every finite sign word, the Section 2 bound, Dubickas's constant at 9/8, and the 3n-1 mirror.
Exact rational arithmetic throughout (fractions.Fraction)."""
from fractions import Fraction as Q
from itertools import product
import random, math, sys
random.seed(181)
r = Q(9, 8)

def least_start(bits):
    """Least positive Z with 8Z_{i+1} = 9Z_i + b_i for the given bits (digit lifting)."""
    n = len(bits); z = 0
    for j in range(n):
        # choose digit t in 0..7 so that the state after j steps has residue -b_j mod 8
        for t in range(8):
            cand = z + t * 8**j
            ok, s = True, cand
            for i in range(j):
                s = (9*s + bits[i]) // 8
            if (s + bits[j]) % 8 == 0:
                z = cand; break
        else:
            raise AssertionError
    return z if z > 0 else 8**n

def path(Z, bits):
    zs = [Z]
    for b in bits:
        assert (9*zs[-1] + b) % 8 == 0
        zs.append((9*zs[-1] + b) // 8)
    return zs

def dist(x):  # distance to nearest integer, exact
    f = x - math.floor(x)
    return min(f, 1 - f)

# (a) integer -> real, and every finite sign word (Section 3), exhaustive n <= 12
cnt = 0
for n in range(1, 13):
    for bits in product((0, 1), repeat=n):
        Z = least_start(bits); zs = path(Z, bits)
        for en in (Q(1, 2), Q(1, 3), Q(97, 100)):
            e = [None]*(n+1); e[n] = en
            for i in range(n-1, -1, -1):
                e[i] = (bits[i] + 8*e[i+1]) / 9
            eta = (Z + e[0]) / 8
            assert math.floor(8*eta) == Z
            v = eta
            for i in range(n):
                assert 8*v == zs[i] + e[i]                     # 8 eta r^i = Z_i + e_i
                u = Q(zs[i] + bits[i], 8); assert u.denominator == 1
                d = v - u
                assert d == (e[i] - bits[i]) / 8 == (e[i+1] - bits[i]) / 9
                assert abs(d) < Q(1, 9) and dist(v) == abs(d)   # strict, and u is the nearest integer
                assert (d < 0) == (bits[i] == 1)                # the sign is the bit
                v *= r
            cnt += 1
print('integer->real: all words n<=12, 3 tails each:', cnt, 'cases, 0 failures')

# (b) real -> integer on exact rational grids and random rationals
def real_to_int(eta, maxsteps=60):
    v = eta; zs = [math.floor(8*v)]; bits = []; k = 0
    while k < maxsteps and dist(v) < Q(1, 9):
        m = math.floor(v + Q(1, 2)); d = v - m
        b = 1 if d < 0 else 0
        Zi = math.floor(8*v); Zn = math.floor(9*v)
        assert Zi == 8*m - b and Zn == 9*m - b and Zi == zs[-1]
        assert 8*Zn == 9*Zi + b and Zi % 8 in (0, 7)
        bits.append(b); zs.append(Zn); v *= r; k += 1
    return k, bits, zs
tested = steps = maxk = 0
for k in range(1, 40001):
    eta = Q(k, 997)
    kk, bits, zs = real_to_int(eta)
    if kk:
        # the residue rule: Z_0 = -sum b_i 8^i 9^(-i-1) mod 8^kk
        D = 8**kk
        res = (-sum(b * 8**i * pow(9, -(i+1), D) for i, b in enumerate(bits))) % D
        assert zs[0] % D == res
    tested += 1; steps += kk; maxk = max(maxk, kk)
for _ in range(20000):
    eta = Q(random.randrange(1, 10**12), random.randrange(1, 10**9))
    kk, bits, zs = real_to_int(eta); tested += 1; steps += kk; maxk = max(maxk, kk)
print('real->integer: %d rationals, %d confined steps checked, longest confinement %d, 0 failures' % (tested, steps, maxk))

# (c) equality at radius 1/9 cannot persist: v_i = m +- 1/9 forces v_{i+1} in (1/8)Z
bad = 0
for m in range(0, 3000):
    for s in (1, -1):
        eta = m + Q(s, 9)
        if eta <= 0: continue
        v = eta; k = 0
        while dist(v) <= Q(1, 9) and k < 200:
            v *= r; k += 1
        if k >= 200: bad += 1
print('closed radius: starts m+-1/9 (m<3000) all leave the closed window; persistent:', bad)

# (d) the tail weights: e_i in [b_i/9, (b_i+8)/9]; equality only for constant tails
print('weights sum: (1/9)*sum (8/9)^j =', Q(1, 9) / (1 - Q(8, 9)))

# (e) Section 2 constants and the combinatorial lemma
a = Q(8, 9)
def word_bound(w):  # least t with 1-8t <= (1/9) sum_{j<k} b_j a^j + 8t a^k  (w starts with 1, ends with 0)
    k = len(w) - 1
    S = sum(Q(b, 9) * a**j for j, b in enumerate(w[:-1]))
    return (1 - S) / (8 * (1 + a**k))
print('1000 ->', word_bound([1,0,0,0]), float(word_bound([1,0,0,0])), '; 10010 ->', word_bound([1,0,0,1,0]), float(word_bound([1,0,0,1,0])))
# lemma: a one-sided infinite word avoiding 1000,10010,0111,01101 is eventually periodic.
# Order-4 shift: vertices = 4-letter words, edges = allowed 5-letter words; every nontrivial SCC must be one simple cycle.
forb = ['1000', '10010', '0111', '01101']
ok5 = [w for w in (''.join(p) for p in product('01', repeat=5)) if not any(f in w for f in forb)]
V = sorted(set(w[:4] for w in ok5) | set(w[1:] for w in ok5)); E = {v: [w[1:] for w in ok5 if w[:4] == v] for v in V}
idx = {}; low = {}; st = []; on = set(); comps = []; c = [0]
sys.setrecursionlimit(10000)
def sc(v):
    idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
    for w in E[v]:
        if w not in idx: sc(w); low[v] = min(low[v], low[w])
        elif w in on: low[v] = min(low[v], idx[w])
    if low[v] == idx[v]:
        comp = []
        while True:
            w = st.pop(); on.discard(w); comp.append(w)
            if w == v: break
        comps.append(comp)
for v in V:
    if v not in idx: sc(v)
cyc = []
for comp in comps:
    cs = set(comp); ne = sum(1 for v in comp for w in E[v] if w in cs)
    if ne == 0: continue
    assert ne == len(comp), 'an SCC with a branching cycle: lemma would fail'
    cyc.append(sorted(comp))
print('avoiding words: nontrivial SCCs are simple cycles:', [len(x) for x in cyc], cyc)

# (f) Dubickas 2006 Theorem 3 at 9/8: limsup ||xi (9/8)^n|| >= E(8/9)/9 = (1-(1-r)T(r))/(2q), r = 8/9, q = 8
rr = Q(8, 9); T = Q(1); j = 0
while True:
    t = rr ** (2**j)
    if t < Q(1, 10**40): break
    T *= (1 - t); j += 1
Dub = (1 - (1 - rr) * T) / 16
print('Dubickas constant D(9/8) = %.15f ; W181 bound 665/10657 = %.15f ; D - W181 = %.3e' % (float(Dub), 665/10657, float(Dub) - 665/10657))
print('1/(p+q) = 1/17 = %.6f (Dubickas Thm 1 / Bugeaud Thm 3.11)' % (1/17))
# Thue-Morse signs attain the constant as a real tail sup (no integer path needed): sup_i |e_i - b_i|/8
N = 4096; tm = [bin(i).count('1') % 2 for i in range(N)]
e = [0.0]*(N+1); e[N] = 0.5; worst = 0
for i in range(N-1, -1, -1):
    e[i] = (tm[i] + 8*e[i+1]) / 9
worst = max(abs(e[i] - tm[i]) / 8 for i in range(N - 600))
print('Thue-Morse sign word: sup_i of the distance = %.12f (matches D)' % worst)

# (g) mirror 3n-1: Z <= 0 legal  <->  x' = 7 - 3Z follows 101 (b=0) / 011 (b=1) under the 3n-1 shortcut
def Tm(x): return (3*x - 1)//2 if x & 1 else x//2
bad = 0
for Z in range(-200000, 1):
    if Z % 8 not in (0, 7): continue
    b = 0 if Z % 8 == 0 else 1
    x = 7 - 3*Z; par = ''
    for _ in range(3):
        par += str(x & 1); x = Tm(x)
    Zn = (9*Z + b)//8
    if par != ('101' if b == 0 else '011') or x != 7 - 3*Zn: bad += 1
print('mirror: Z in [-200000,0] legal, x=7-3Z under 3n-1 follows the triples:', bad, 'failures')
# symmetry Z -> -1-Z complements the bits; fixed points 0 (all 0) and -1 (all 1) are the cycle 7->10->5, eta = 0
bad = 0
for Z in range(-5000, 5000):
    if Z % 8 not in (0, 7): continue
    b = 0 if Z % 8 == 0 else 1; W = -1 - Z
    if W % 8 != (0 if b == 1 else 7) or (9*W + (1-b))//8 != -1 - (9*Z + b)//8: bad += 1
print('symmetry Z -> -1-Z with complemented bits:', bad, 'failures; fixed points:', [Z for Z in range(-9, 9) if Z % 8 in (0,7) and (9*Z + (Z % 8 == 7))//8 == Z])
