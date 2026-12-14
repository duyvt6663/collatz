#!/usr/bin/env python3
"""Review of W126 / N160 (the O(R^2/ln R) sharpening of N156), both signs where relevant.

(a) the exit of a d=0 matched run of length l from z = 2^l u is z_out = 3^a u (a = ones in the run), exact big ints
(b) at d = 0 the h-step disagreement mask after the exit, together with the h actual bits, determines z_out mod 2^h:
    exhaustive bijection residues <-> masks, h = 3..10, via the genuine-pair construction x realising the word, y = x - z
(c) binomial residue masses: max_c P(Bin(n,q) = c mod 2^(h-2)) * 2^(h-2) for n = sqrt(R) - h, and the rigorous
    bound U = maxmass * (1+e^-1)^h  versus W126's claimed e^(-h/10); smallest R where U <= e^(-h/10)
(d) Monte Carlo of E[e^-J] for the mask after a long run (R = 2^25, 2^30, 2^40) versus e^(-h/10)
(e) constants: 15*30000*5 ln2; D < 40000 R^2 only for ln R > 50; D/k at the upper end of the range; range non-empty
"""
import math, random
random.seed(126)
q = math.log(2)/math.log(3)
def T(x, s): return (3*x + s)//2 if x & 1 else x//2

# (a)
for s in (1, -1):
    for trial in range(300):
        l = random.randrange(1, 300); u = random.getrandbits(64) | 1; u *= random.choice([1, -1])
        z = u << l; a = 0
        for _ in range(l):
            B = 1 if random.random() < q else 0
            assert z % 2 == 0          # matched: z even at d = 0
            z = (3**B * z) // 2; a += B
        assert z == 3**a * u and z % 2 != 0
print("(a) d=0 run from 2^l u exits at 3^a u, odd: ok (600 random runs, both signs)")

# (b)
for s in (1, -1):
    for h in range(3, 11):
        for trial in range(10):
            word = [1 if random.random() < q else 0 for _ in range(h)]
            # an integer x (any lift) realising the actual word: build x mod 2^h by Terras inversion
            def wordof(x, n):
                w = []
                for _ in range(n): w.append(x & 1); x = T(x, s)
                return w
            X = next(x for x in range(1 << h) if wordof(x, h) == word) + (random.getrandbits(40) << h)
            masks = set()
            for zr in range(1 << h):
                z = zr + (random.getrandbits(40) << h) * random.choice([1, -1])
                y = X - z          # signed integers allowed
                masks.add(tuple(a ^ b for a, b in zip(wordof(X, h), wordof(y, h))))
            assert len(masks) == 1 << h
print("(b) residues z mod 2^h <-> h-step masks (d = 0 start, fixed actual word): bijection for h = 3..10, both signs")

# (c)
def lbinom(n, k): return math.lgamma(n+1) - math.lgamma(k+1) - math.lgamma(n-k+1)
def maxclass(n, m):
    lo = max(0, int(n*q - 12*math.sqrt(n)) - m); hi = min(n, int(n*q + 12*math.sqrt(n)) + m)
    mass = [0.0]*m
    for k in range(lo, hi+1):
        mass[k % m] += math.exp(lbinom(n, k) + k*math.log(q) + (n-k)*math.log(1-q))
    return max(mass), sum(mass)
first_ok = None
print("(c)   R        h   n=sqrt(R)-h   m*maxmass   U=maxmass*(1+1/e)^h   e^(-h/10)")
for e10 in [6, 7, 7.5, 8, 9, 10, 12, 14, 16]:
    R = 10**e10; h = int(math.log2(R)/5); n = int(math.isqrt(int(R))) - h; m = 2**(h-2)
    mx, tot = maxclass(n, m)
    U = mx * (1 + math.exp(-1))**h
    print(f"    1e{e10:<5} {h:3d} {n:12d}   {mx*m:9.5f}   {U:12.5f}          {math.exp(-h/10):.5f}  {'ok' if U <= math.exp(-h/10) else 'not yet'}")
for lg in range(10, 200):
    R = 2.0**lg; h = int(lg/5); 
    if h < 3: continue
    n = int(math.sqrt(R)) - h; m = 2**(h-2)
    mx = 1/m + 1/math.sqrt(2*math.pi*n*q*(1-q))  # 1/m + (local CLT max atom), upper bound used only to locate the threshold
    if mx * (1 + math.exp(-1))**h <= math.exp(-h/10):
        first_ok = lg; break
print(f"    with maxmass ~ 1/m + max atom, U <= e^(-h/10) first holds at R = 2^{first_ok} (h = {first_ok//5})")

# (d)
def mask_J(zout, h, s):
    d, z, J = 0, zout, 0
    for _ in range(h):
        B = 1 if random.random() < q else 0
        A = (B - z) & 1
        d2 = d + B - A
        # exact rational arithmetic (powers of 3 in the denominator when d2 < 0), then back to a 2-adic integer
        from fractions import Fraction as F
        zf = (F(3)**B * z + s*(B - F(3)**d2 * A)) / 2
        z, d = zf, d2
        J += A ^ B
        # parity of a Fraction with odd denominator
        z = z if isinstance(z, F) else F(z)
        z = z.numerator * pow(z.denominator, -1, 1 << 80) % (1 << 80) if z.denominator != 1 else z.numerator
    return J
for lg in (25, 30, 40):
    R = 2**lg; h = lg // 5; l = int(math.isqrt(R))
    tot = 0.0; trials = 4000
    for _ in range(trials):
        u = random.getrandbits(64) | 1
        a = random.binomialvariate(l, q)                       # ones among the run's actual bits (Python >= 3.12)
        zout = (pow(3, a, 1 << 80) * u) % (1 << 80)          # only z_out mod 2^h matters for the mask
        tot += math.exp(-mask_J(zout, h, 1))
    print(f"(d) R=2^{lg} (h={h}, run length sqrt R={l}): E[e^-J] ~ {tot/trials:.4f}  vs claimed bound e^(-h/10) = {math.exp(-h/10):.4f}"
          f"; heuristic ((1+1/e)/2)^h = {((1+math.exp(-1))/2)**h:.4f}")

# (e)
lo = 1e10
while not (lo**(1/3) <= math.sqrt(lo*math.log(lo))/5000): lo *= 1.1
print(f"(e) W126 range (lnN)^(1/3) <= sqrt(lnN lnlnN)/5000 is non-empty from lnN ~ {lo:.1e}")
print(f"(e) leading constant 15*30000*5*ln2 = {15*30000*5*math.log(2):.0f} < 2,000,000")
print(f"    D = 2e6 R^2/lnR < 40000 R^2 iff ln R > 50, i.e. R > {math.exp(50):.2e}")
for LN in (1e20, 1e30, 1e60, 1e100):
    R = math.sqrt(LN*math.log(LN))/5000; Dv = 2e6*R*R/math.log(R); kv = LN/(0.949956*math.log(2))
    print(f"    lnN={LN:.0e}: R_max={R:.3e}, D/lnN = {Dv/LN:.3f}, k/lnN = {kv/LN:.3f}, lower end (lnN)^(1/3) = {LN**(1/3):.3e}"
          f" -> range {'non-empty' if LN**(1/3) <= R else 'EMPTY'}")
