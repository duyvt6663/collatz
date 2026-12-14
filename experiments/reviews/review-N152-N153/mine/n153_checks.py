# Independent checks for N153: two-bit selectors, first loss at 39+j and exact gain (own search code),
# the relative-entropy chain on random laws, and the sign test.
import math, random, sys
from functools import lru_cache
sys.setrecursionlimit(10000)
random.seed(153)
U = '1110110110110110110110101010101101111'
ln2, ln3 = math.log(2), math.log(3)
q = ln2/ln3; r = 1-q
def T(x, s=1): return (3*x+s)//2 if x % 2 else x//2
def word_of(x, n, s=1):
    w = []
    for _ in range(n):
        w.append('1' if x % 2 else '0'); x = T(x, s)
    return ''.join(w), x
def seed_class(w, s=1):
    # smallest positive x in [1, 2^n] with parity word w, built bit by bit (own construction)
    n = len(w); x = 0
    for i in range(n):
        # choose bit i of x so that the i-th parity matches
        for bit in (0, 1):
            cand = x + bit*2**i
            if word_of(cand + 2**n, i+1, s)[0] == w[:i+1]:
                x = cand; break
    return x if x > 0 else 2**n
print("(a) selector residues and word after the restart, both selectors, j = 0..40, 40 random lifts each")
for j in range(41):
    for sel, want in (('11', 'x = 8 mod 9'), ('10', 'x = 1 mod 3')):
        w = sel + U + '1'*j + '00'; n = len(w)
        base = seed_class(w)
        for _ in range(40):
            y = base + 2**n*random.randint(0, 10**12)
            assert word_of(y, n)[0] == w
            x = T(T(y))
            assert word_of(x, 39+j)[0] == U + '1'*j + '00'
            if sel == '11': assert x % 9 == 8
            else: assert x % 3 == 1
print("    ok: '11' forces x = 8 mod 9 (gain two), '10' forces x = 1 mod 3 (gain one)")
print("(b) own search: first prefix where an equal-time rival has more odd steps, and its maximal gain")
@lru_cache(maxsize=None)
def best(y, n):
    # max number of inverse odd moves on a reverse path of length <= n ending (forward) at y
    if n == 0: return 0
    if y % 3 == 0: return 0            # multiples of 3 have only doubling predecessors, which stay = 0 mod 3
    b = best(2*y, n-1)
    if y % 3 == 2:
        b = max(b, 1 + best((2*y-1)//3, n-1))
    return b
def capped_best(y, n, cap):
    # max odd moves, but stop exploring once cap reached (branch and bound)
    @lru_cache(maxsize=None)
    def go(y, n, need):
        if need <= 0: return True
        if need > n or y % 3 == 0: return False
        if y % 3 == 2 and go((2*y-1)//3, n-1, need-1): return True
        return go(2*y, n-1, need)
    k = 0
    while k < cap and go(y, n, k+1): k += 1
    return k
results = {}
for j in list(range(0, 9)) + [20, 27, 28, 29, 30, 32]:
    for sel in ('11', '10'):
        w = sel + U + '1'*j + '00'; n = len(w)
        base = seed_class(w)
        for trial in range(3 if j < 9 else 2):
            y = base + 2**n*random.randint(0, 10**9)
            x = T(T(y))
            z = x; m = 0; first = None
            for i in range(1, 39+j+1):
                m += z % 2; z = T(z)
                mx = capped_best(z, i, m+4)
                if mx > m:
                    first = (i, mx - m); break
            results.setdefault((j, sel), set()).add(first)
for (j, sel), v in sorted(results.items()):
    print("    j=%d selector %s: (first loss step, gain) = %s ; expected (%d, %d)" % (j, sel, sorted(v), 39+j, 2 if sel == '11' else 1))
    assert v == {(39+j, 2 if sel == '11' else 1)}
print("(c) relative-entropy chain on random laws: d*D(P||Q_k) >= sum_p D(P_p||Q_d) >= (k-d+1) D(mix||Q_d)")
def kl(P, Q):
    return sum(p*math.log(p/Q[w]) for w, p in P.items() if p > 0)
def bern(dd):
    return {format(i, '0%db' % dd): q**bin(i).count('1')*r**(dd-bin(i).count('1')) for i in range(2**dd)}
worst = 0.0
for trial in range(300):
    k = random.randint(4, 11); d = random.randint(1, k//2)
    # random law: mixture of a random Markov chain and a random sparse law
    a, b = random.random(), random.random()
    P = {}
    for i in range(2**k):
        wd = format(i, '0%db' % k)
        pr = 1.0; prev = '0'
        for c in wd:
            p1 = a if prev == '1' else b
            pr *= p1 if c == '1' else 1-p1; prev = c
        P[wd] = pr*(random.random()**3 if trial % 2 else 1.0)
    s = sum(P.values()); P = {w: v/s for w, v in P.items()}
    Qk, Qd = bern(k), bern(d)
    full = kl(P, Qk)
    margs = []
    for p in range(k-d+1):
        M = {}
        for wd, v in P.items(): M[wd[p:p+d]] = M.get(wd[p:p+d], 0) + v
        margs.append(M)
    sum_p = sum(kl(M, Qd) for M in margs)
    mix = {}
    for M in margs:
        for wd, v in M.items(): mix[wd] = mix.get(wd, 0) + v/(k-d+1)
    assert d*full >= sum_p - 1e-12 and sum_p >= (k-d+1)*kl(mix, Qd) - 1e-12
    worst = max(worst, (k-d+1)*kl(mix, Qd)/max(d*full, 1e-300))
print("    300 random laws ok; worst ratio (k-d+1)D(mix)/(d D(full)) = %.3f <= 1" % worst)
print("(d) binary relative entropy >= u ln(u/p) - u + p, and the u/p -> 1 consequence")
for _ in range(100000):
    p = random.random()**4; u = random.random()
    if 0 < u < 1 and 0 < p < 1:
        kb = u*math.log(u/p) + (1-u)*math.log((1-u)/(1-p))
        assert kb >= u*math.log(u/p) - u + p - 1e-12
for eps in (0.1, 0.01, 0.001):
    # largest |u/p - 1| allowed when p*phi(u/p) <= eps*p, phi(s) = s ln s - s + 1
    phi = lambda s: s*math.log(s) - s + 1 if s > 0 else 1
    lo = min(s/1000 for s in range(1, 3000) if phi(s/1000) <= eps); hi = max(s/1000 for s in range(1, 3000) if phi(s/1000) <= eps)
    print("    phi(u/p) <= %.3f forces u/p in [%.3f, %.3f]" % (eps, lo, hi))
print("(e) sign test: N150's gluing identity and the selectors under 3n-1")
V = {6:'1101001111111111111111101011011000000', 4:'1010111111111111111111100011011000000', 5:'0110111111111111111111100011011000000'}
def coeff(w):
    c = 0
    for i, b in enumerate(w):
        if b == '1': c = 3*c + 2**i
    return c
for c, v in V.items():
    plus = 3**25*c + coeff(U) - 3*coeff(v)
    minus = 3**25*c - coeff(U) + 3*coeff(v)
    print("    c=%d: 3n+1 identity value = 2^38? %s ; 3n-1 analogue 3^25 c - C(U) + 3C(V) = 2^38? %s" % (c, plus == 2**38, minus == 2**38))
# selector residues for the mirror: (9y-5)/4 and (3y-1)/4
res11 = set(); res10 = set()
for y in range(1, 20000, 2):
    a = T(y, -1)
    if a % 2: res11.add(T(a, -1) % 9)
    else: res10.add(T(a, -1) % 3)
print("    3n-1: after '11' x mod 9 in %s ; after '10' x mod 3 in %s (3n+1 gives {8} and {1})" % (sorted(res11), sorted(res10)))
