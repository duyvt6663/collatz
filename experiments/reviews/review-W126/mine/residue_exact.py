# Exact check of W126's residue step (both signs).
# A d=0 matched run starting at z = 2^l * u (u odd) ends at z_out = 3^a u, a = ones in the run.
# For the next h actual bits B and the pair rule
#   A = B - z (mod 2), d' = d + B - A, 2 z' = 3^B z + s*B - s*3^{d'} A   (s=+1: 3n+1, s=-1: 3n-1)
# the disagreement mask is a function of z_out mod 2^h.  Checks:
#  (i)  mask depends on a only through a mod 2^(h-2);  (ii) distinct classes -> distinct masks (fixed B);
#  (iii) P(mask | B) <= 2^-(h-2) + 2*max atom of Bin(n,q);  (iv) exact E e^{-J} vs C((1+1/e)/2)^h and e^{-h/10}.
import math, random, itertools
from fractions import Fraction as F
q = math.log(2)/math.log(3); r = 1-q
def par(x):  # parity of a rational with odd denominator
    return x.numerator % 2 if isinstance(x, F) else x % 2
def mask(zout, Bw, s):
    d, z, J, out = 0, F(zout), 0, []
    for B in Bw:
        if d == 0 and z == 0:   # met: continue with equal bits
            out.append(0); continue
        A = (B - par(z)) % 2
        d2 = d + B - A
        z = (3**B * z + s*B - s*F(3)**d2 * A) / 2
        assert z.denominator % 2 == 1
        out.append(int(A != B)); J += (A != B); d = d2
    return tuple(out), J
def run_check(seed, s, hs=range(3, 10)):
    rnd = random.Random(seed); rows = []
    for h in hs:
        m = 2**(h-2)
        for trial in range(3):
            u = rnd.randrange(1, 10**6) | 1
            if rnd.random() < 0.5: u = -u
            l = rnd.randrange(max(h+1, 4*h), 400)   # run length
            n = l - h                               # unrevealed trials
            a0 = rnd.randrange(0, h+1)              # ones among the revealed first h bits
            # run dynamics: z = 2^l u -> 3^a u after l matched steps, next step is a disagreement
            z = F(2**l * u); a = 0
            bits = [1 if rnd.random() < q else 0 for _ in range(l)]
            for B in bits:
                assert par(z) == 0
                z = (3**B * z + s*B - s*B) / 2      # d=0, d'=0, A=B
                a += B
            assert z == 3**a * u and par(z) == 1
            pmf = [math.comb(n, k) * q**k * r**(n-k) for k in range(n+1)]
            cls = [0.0]*m
            for k, p in enumerate(pmf): cls[(a0+k) % m] += p
            maxatom = max(pmf)
            EJ = 0.0; worst = 0.0
            for Bw in itertools.product((0, 1), repeat=h):
                pB = q**sum(Bw) * r**(h-sum(Bw))
                seen = {}
                for c in range(m):
                    mk, J = mask(3**c * u, Bw, s)
                    mk2, J2 = mask(3**(c+m) * u, Bw, s)          # (i) period 2^(h-2)
                    assert (mk, J) == (mk2, J2)
                    assert mk not in seen                       # (ii) injective in the class
                    seen[mk] = c
                    EJ += pB * cls[c] * math.exp(-J)
                    worst = max(worst, cls[c])
                    assert mk[0] == 1                           # z_out odd: first step disagrees
            bound_iii = 1/m + 2*maxatom
            assert worst <= bound_iii + 1e-15                    # (iii)
            rhs = 2**h * bound_iii * ((1+math.exp(-1))/2)**h     # sum_masks bound*e^{-J}
            rows.append((h, l, n, round(worst*m, 4), round(EJ, 5), round(rhs, 4), round(math.exp(-h/10), 4)))
    return rows
for s in (+1, -1):
    print("sign", "+1 (3n+1)" if s > 0 else "-1 (3n-1)")
    print(" h   l    n  m*maxclass  exact E e^-J   bound 2^h*(1/m+2maxatom)*((1+1/e)/2)^h   e^-h/10")
    for row in run_check(12345 + s, s):
        print(" %d %4d %4d  %8.4f    %.5f       %.4f                                  %.4f" % row)
print("all assertions (i)-(iii) passed for both signs")
