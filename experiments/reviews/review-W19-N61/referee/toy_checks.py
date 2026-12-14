"""Referee toy checks for W19 sections 3-4 (both signs).

1. Interval/residue count with the starting height cancelled: for every cell, start height h0
   and word of n odd steps, the number of odd x (not divisible by 3) in the W19 start interval
   that realise the word is at most m - m//3 with m = 1 + floor(W*/2^(f_n - H + 1)).
2. Real trajectory segments of q = 41 odd states, all >= B, for 3x+1 and 3x-1: the height
   sandwich, the cost bound c_j(H) <= 128 u, nonnegative adjusted costs, and the window inequality
   (q-n)T - sum_{c_i<T}(T-c_i) <= 128 n q U + n T  computed from the actual windows.
"""
import random
from decimal import Decimal as Dd, getcontext
from fractions import Fraction as Fr
from math import floor, factorial
getcontext().prec = 60
LN2, LN3 = Dd(2).ln(), Dd(3).ln()
p, q, n = 65, 41, 5
B = 4000
A = B                    # cap, in units V = 1
delta = p * LN2 - q * LN3
assert delta > 0
eta = delta + Dd(q) / (3 * B - 1)
E = eta / LN2
assert 4 * q * eta < 12

def ell(H): return floor(Fr(64) * (1 - Fr(1, 2**H)))
def word(x, sign, k):
    out = []
    for _ in range(k):
        y = 3 * x + sign
        a = (y & -y).bit_length() - 1
        out.append(a); x = y >> a
    return out, x

cuts = sorted({(-j * p) % q for j in range(n + 1)}) + [q]
cells = [(z, w) for z, w in zip(cuts, cuts[1:]) if w > z]
checks = worst = 0
for sign in (1, -1):
    for z, w in cells:
        f = [(z + j * p) // q for j in range(n + 1)]
        Wstar = Fr(A) * (Fr(69315, 100000) * Fr(w - z, q) * (1 + Fr(w, q)) + Fr(12, q))
        for h0 in range(6):
            lo = Dd(B) * Dd(2) ** (Dd(h0) + Dd(z) / q) * (-2 * eta).exp()
            hi = Dd(B) * Dd(2) ** (Dd(h0) + Dd(w) / q)
            groups = {}
            for x in range(int(lo), int(hi) + 1):
                if x % 2 == 0 or x % 3 == 0 or not (lo <= x < hi):
                    continue
                wd, _ = word(x, sign, n)
                H = h0
                for j, a in enumerate(wd, 1):
                    H = H + f[j] - f[j - 1] - a
                groups.setdefault((tuple(wd), H), []).append(x)
            for (wd, H), xs in groups.items():
                s = sum(wd)
                assert s == f[n] + h0 - H
                m = 1 + floor(Wstar / Fr(2) ** (f[n] - H + 1))
                bound = m - m // 3
                checks += 1
                worst = max(worst, len(xs) / bound)
                assert len(xs) <= bound, (sign, z, w, h0, wd, len(xs), bound)
print(f"part 1: {checks} (cell, h0, word) classes, both signs; max count/bound = {worst:.3f}; no violation")

# part 2: real segments
T = 70   # 32 n >= 2T needs T <= 80
assert 32 * n >= 2 * T
phi = [0]
while phi[-1] < T:
    phi.append(min(T, phi[-1] + ell(len(phi))))
def PHI(h): return phi[h] if h < len(phi) else T
def gcost(Rj):
    v = Fr(69315 * Rj, 100000 * q)
    return max(64 * 2**16, floor(2**23 * sum((-v)**k / factorial(k) for k in range(6))))
random.seed(1)
segs = 0; tot_lhs = tot_rhs = 0; minslack = None
for sign in (1, -1):
    tries = 0
    while tries < 4000:
        tries += 1
        x0 = random.randrange(B << 8, B << 40) | 1
        if x0 % 3 == 0: continue
        xs = [x0]; x = x0; words = []
        for _ in range(q - 1):
            y = 3 * x + sign; a = (y & -y).bit_length() - 1; x = y >> a
            xs.append(x); words.append(a)
        if min(xs) < B or len(set(xs)) < q: continue
        segs += 1
        s = [0]
        for a in words: s.append(s[-1] + a)
        y0 = Dd(x0 / B).ln() / LN2 if False else (Dd(x0) / B).ln() / LN2
        h, r = [], []
        for i in range(q):
            yi = y0 + Dd(i * p) / q + E
            fl = int(yi // 1)
            h.append(fl - s[i]); r.append(yi - fl)
            lx = (Dd(xs[i]) / B).ln() / LN2
            assert h[i] + r[i] - 2 * E - Dd(10)**-40 <= lx <= h[i] + r[i] + Dd(10)**-40
            assert h[i] >= 0
        u = [Dd(2) ** (-r[i]) * (1 - Dd(2) ** (-h[i])) for i in range(q)]
        U = sum(u) / q
        lhs = 0
        for i in range(q - n):
            qr = q * r[i]
            z = max(c for c in cuts if c <= qr); w = min(c for c in cuts if c > qr)
            f = [(z + j * p) // q for j in range(n + 1)]
            c = PHI(h[i]) - PHI(h[i + n])
            for j in range(1, n + 1):
                assert f[j] - f[j - 1] == int((qr + j * p) // q) - int((qr + (j - 1) * p) // q)
                Rj = (z + j * p) % q + (w - z)
                assert r[i + j] <= Dd(Rj) / q
                H = h[i + j]
                cj = floor(Fr(gcost(Rj), 2**16) * (1 - Fr(1, 2**H)))
                assert ell(H) <= cj <= 128 * u[i + j] + Dd(10)**-30
                assert cj + PHI(h[i + j - 1]) - PHI(H) >= 0
                c += cj
            if c < T: lhs += T - c
        rhs_slack = 128 * n * q * U + n * T - ((q - n) * T - lhs)
        assert rhs_slack >= 0
        minslack = rhs_slack if minslack is None else min(minslack, rhs_slack)
        if segs % 200 == 0: break
print(f"part 2: {segs} real segments (3x+1 and 3x-1); sandwich, cost and window inequality hold; min slack {float(minslack):.1f}")
