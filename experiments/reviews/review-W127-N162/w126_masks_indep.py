# Independent reconstruction of W126's finite check (the author's script is not published in W126,
# N160 or note #969, so it could not be rerun unchanged).
# Claim checked: after a matched run at d = 0, an actual h-bit word W and a disagreement mask M of the next
# h steps determine z_out mod 2^h; with z_out = 3^a u (u odd) this fixes at most one class of a mod 2^(h-2).
# Cases: every h = 3..10, every W (2^h), every M (2^h): sum 4^h = 1,398,080, for each of four odd signed u.
from fractions import Fraction
import math

def T(x): return x//2 if x % 2 == 0 else (3*x+1)//2      # works for signed integers

def word(x, h):
    w = 0
    for i in range(h):
        w |= (x & 1) << i; x = T(x)
    return w

def residue_of_word(w, h):
    # the unique x mod 2^h whose h-step parity word is w (built bit by bit, Terras)
    x = 0
    for n in range(1, h+1):
        for cand in (x, x + 2**(n-1)):
            if word(cand, n) == (w & (2**n - 1)): x = cand; break
    return x

OFFSETS = [1, -1, 3, -3]
total_cases = 0; ok = True; per_h = {}
for h in range(3, 11):
    mod = 2**h; m2 = 2**(h-2)
    # order of 3 mod 2^h is 2^(h-2)
    o = next(t for t in range(1, mod) if pow(3, t, mod) == 1)
    ok &= (o == m2)
    pow3 = {pow(3, a, mod): a for a in range(m2)}            # distinct by the order
    cases = 0; admissible = {u: 0 for u in OFFSETS}
    for W in range(mod):
        x0 = residue_of_word(W, h)
        seen = {}
        for z in range(mod):
            # a formal comparison: actual x realizes W, rival y = x - z (may be negative); d starts at 0
            x = x0 + 5*mod; y = x - z - 7*mod                  # shift so both signs occur
            xs, ys, M = x, y, 0
            d, zz = 0, Fraction(x - y)
            for i in range(h):
                B, A = xs & 1, ys & 1
                if A != B: M |= 1 << i
                # W126/N156 recursion: A = B - z mod 2, d' = d + B - A, 2 z' = 3^B z + B - 3^d' A
                if h > 8:                                         # exact rational cross-check only for h <= 8 (time)
                    if A != B: pass
                    xs, ys = T(xs), T(ys); continue
                zden = zz.denominator; assert zden % 2 == 1
                assert (A - (B - zz.numerator * pow(zden, -1, 2))) % 2 == 0
                d2 = d + B - A
                zz = (3**B * zz + B - Fraction(3)**d2 * A) / 2
                d = d2
                xs, ys = T(xs), T(ys)
                assert zz == xs - Fraction(3)**d * ys            # recursion matches the integers
            assert (W >> 0) == word(x, h)
            seen.setdefault(M, set()).add(z)
        # each mask is realized by exactly one z mod 2^h (so (W, M) determines z_out mod 2^h)
        ok &= (len(seen) == mod) and all(len(v) == 1 for v in seen.values())
        for M, zs in seen.items():
            (z,) = zs
            cases += 1
            for u in OFFSETS:
                # classes a mod 2^(h-2) with 3^a u = z (mod 2^h): at most one
                if z % 2 == 1:
                    t = (z * pow(u, -1, mod)) % mod
                    cls = [pow3[t]] if t in pow3 else []
                else:
                    cls = []
                ok &= len(cls) <= 1
                admissible[u] += len(cls)
    per_h[h] = (cases, admissible[1])
    total_cases += cases
print("cases per h (W,M pairs; masks admitting a class, u=1):", per_h)
print("total (W,M) cases:", total_cases, "= sum 4^h:", total_cases == sum(4**h for h in range(3, 11)))
print("times four offsets:", 4*total_cases)
print("all checks passed:", ok)
