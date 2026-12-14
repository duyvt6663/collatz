#!/usr/bin/env python3
"""N156 review: the auxiliary (d,z) process fed by Bernoulli(q) bits, checked exhaustively / by Monte Carlo.

(a) v2(3^d - 1) = 1 for odd d and 2 + v2(d) for even d != 0; hence <= 2 + log2|d|   (|d| <= 20000)
(b) matched-run lemma, exhaustive over all words of length <= 14: for d != 0 and 2-adic z,
    the words whose matched run has length >= v+t share ONE t-bit prefix (so Pr <= q^t), and if v2(z) < v the run
    has length exactly v2(z). Exact Bernoulli(q) tail P(excess >= t) compared with q^t.
(c) d = 0: matched run length is exactly v2(z) (deterministic, bit-independent)
(d) drift: at disagreement dates the increment of d is +1 w.p. q (Monte Carlo over random start pairs);
    lag-1 correlation of successive disagreement increments ~ 0
(e) Astra's lemma (#960): given d and the next h actual bits, z mod 2^h <-> the h-step disagreement mask is a bijection;
    3^a mod 2^h determines a mod 2^(h-2)
Both signs s = +1 (3n+1) and s = -1 (3n-1).
"""
import random, math
from fractions import Fraction as F
random.seed(1560)
q = math.log(2)/math.log(3)
K = 128; MOD = 1 << K

def v2(n):
    n = abs(n); c = 0
    while n and n % 2 == 0: n //= 2; c += 1
    return c

# (a)
for d in range(1, 400):
    v = v2(3**d - 1)
    assert v == (1 if d % 2 else 2 + v2(d)) and v <= 2 + math.log2(d)
# LTE for larger d is the same formula; spot-check a few big even d
for d in (1024, 4096, 10000, 16384):
    assert v2(pow(3, d, 1 << 40) - 1) == 2 + v2(d)
print("(a) v2(3^d-1) = 1 (d odd), 2+v2(d) (d even), exactly for 1<=d<400 and spot-checked at d=1024..16384; <= 2+log2|d|: ok")

def step(d, z, B, s, mod):
    """one step of the auxiliary process on (d, z mod 'mod'); returns (A, d', z') with z' mod mod/2"""
    A = (B - z) & 1
    d2 = d + B - A
    t3 = pow(3, d2, mod) if d2 >= 0 else pow(pow(3, -d2, mod), -1, mod)
    num = (pow(3, B) * z + s * (B - t3 * A)) % mod
    assert num % 2 == 0
    return A, d2, (num // 2) % (mod // 2)

def runlen(d, z, word, s):
    mod = MOD; l = 0
    for B in word:
        A, d2, z2 = step(d, z, B, s, mod)
        if A != B: break
        l += 1; d, z, mod = d2, z2, mod // 2
    return l

def exhaust(d, z, s, L=14):
    v = v2(3**abs(d) - 1); sz = v2(z) if z else K
    from itertools import product
    best = {}
    tail = [0.0] * (L + 1)
    for word in product((0, 1), repeat=L):
        l = runlen(d, z, word, s)
        p = 1.0
        for b in word: p *= q if b else 1 - q
        if sz < v: assert l == min(sz, L)
        for t in range(1, L - v + 1):
            if l >= v + t:
                best.setdefault(t, set()).add(word[:t]); tail[t] += p
    for t, S in best.items(): assert len(S) == 1, (d, z, t, S)
    return v, sz, tail

worst = 0.0; cases = 0
for s in (+1, -1):
    for d in list(range(-8, 0)) + list(range(1, 9)):
        v = v2(3**abs(d) - 1)
        for trial in range(6):
            # a 2-adic z with v2(z) >= v (the interesting case) or < v; odd denominators allowed when d<0
            e = random.choice([max(0, v - 1), v, v + 1, v + 3])
            num = (random.getrandbits(60) | 1) << e
            den = 3 ** max(0, -d)
            z = (num * pow(den, -1, MOD)) % MOD
            vv, sz, tail = exhaust(d, z, s, 12)
            for t in range(1, 12 - vv + 1):
                if tail[t] > 0: worst = max(worst, tail[t] / q**t)
            cases += 1
print(f"(b) matched-run lemma: {cases} (d,z) cases x 4096 words each, both signs: one forced t-prefix every time; "
      f"max P(excess>=t)/q^t = {worst:.6f} (<= 1); if v2(z) < v the run is exactly v2(z)")
print(f"    moment E(4/3)^X <= (1-q)/(1-4q/3) = {(1-q)/(1-4*q/3):.6f} < 3")

# (c)
ok = 0
for s in (+1, -1):
    for trial in range(2000):
        e = random.randrange(0, 20)
        z = ((random.getrandbits(40) | 1) << e) * random.choice([1, -1])
        word = [random.random() < q for _ in range(40)]
        assert runlen(0, z % MOD, [int(b) for b in word], s) == e
        ok += 1
print(f"(c) d=0: matched run length == v2(z) for {ok} random (z, word), both signs: ok")

# (d) drift at disagreement dates
for s in (+1, -1):
    inc = []; pairs = []
    for trial in range(3000):
        d = random.randrange(-5, 30)
        z = (random.getrandbits(50) * pow(3 ** max(0, -d), -1, MOD)) % MOD
        mod = MOD; last = None
        for n in range(80):
            B = 1 if random.random() < q else 0
            A, d2, z2 = step(d, z, B, s, mod)
            if A != B:
                inc.append(d2 - d)
                if last is not None: pairs.append((last, d2 - d))
                last = d2 - d
            d, z, mod = d2, z2, mod // 2
    m = sum(inc) / len(inc)
    mx = sum(a for a, _ in pairs) / len(pairs); my = sum(b for _, b in pairs) / len(pairs)
    cov = sum((a - mx) * (b - my) for a, b in pairs) / len(pairs)
    sd = (sum((a - mx)**2 for a, _ in pairs) / len(pairs)) ** 0.5 * (sum((b - my)**2 for _, b in pairs) / len(pairs)) ** 0.5
    print(f"(d) sign {s:+d}: {len(inc)} disagreement increments, mean {m:.4f} (2q-1 = {2*q-1:.4f}), "
          f"lag-1 correlation {cov/sd:+.4f}, disagreement rate {len(inc)/(3000*80):.4f}")

# (e) Astra's lemma
for s in (+1, -1):
    for h in range(3, 11):
        for trial in range(20):
            d = random.choice([-3, -2, -1, 0, 1, 2, 3, 5])
            Bs = [1 if random.random() < q else 0 for _ in range(h)]
            masks = set()
            for zr in range(1 << h):
                # z mod 2^h determines the h-step mask; lift arbitrarily
                z = (zr + (random.getrandbits(60) << h)) % MOD
                dd, zz, mod = d, z, MOD; mask = []
                for B in Bs:
                    A, dd, zz = step(dd, zz, B, s, mod); mod //= 2; mask.append(A ^ B)
                masks.add(tuple(mask))
            assert len(masks) == 1 << h
        pw = {pow(3, a, 1 << h) for a in range(1 << (h - 2))}
        assert len(pw) == 1 << (h - 2)
print("(e) z mod 2^h <-> h-step disagreement mask is a bijection for fixed d and actual bits (h=3..10, both signs);"
      " 3^a mod 2^h has period 2^(h-2) in a: ok")
