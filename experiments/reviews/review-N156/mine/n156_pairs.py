#!/usr/bin/env python3
"""N156 review: check the (d,z) bookkeeping on GENUINE rivals of real trajectories, both signs.

For a random actual start x and every rival y whose first meeting with x is at step e <= EMAX,
compute d_j (rival minus actual odd count from j to e) and z_j = x_j - 3^{d_j} y_j exactly, and test:
  (1) the one-step rule 2z' = 3^B z + s(B - 3^{d'} A),  d' = d + B - A   (s = +1: 3n+1, s = -1: 3n-1)
  (2) disagreement iff z is odd (2-adically), A = B - z mod 2
  (3) product formula 3^{d_j} y_j / x_j = prod_x(1+s/(3u)) / prod_y(1+s/(3u))
  (4) d=0 matched runs have length exactly v2(z) at entry
  (5) d!=0 matched runs: if v2(z) < v = v2(3^d-1) the run has length v2(z); otherwise run >= v+t forces
      the first t bits to equal the unique word fixed by C(W)/3^a = -z/(1-3^d) mod 2^(m-v)
  (6) the sum of the +-1 increments at disagreement dates equals -d_0 exactly; the meeting step is a disagreement
Also prints, per meeting lag e, the largest d_0 over all rivals (illustration only: small heights, not N156's regime).
"""
import random, sys
from fractions import Fraction as F
random.seed(156)
K = 200  # 2-adic precision

def T(x, s): return (3*x + s)//2 if x & 1 else x//2
def preds(w, s):
    out = [2*w]
    t = 2*w - s
    if t % 3 == 0:
        u = t//3
        if u > 0 and u & 1: out.append(u)
    return out
def v2(n):
    n = abs(n); c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
def v2f(z):  # z Fraction with odd denominator
    return v2(z.numerator) if z != 0 else 10**9
def mod2k(z, k=K):
    m = 1 << k
    return (z.numerator * pow(z.denominator, -1, m)) % m

def check(x0, s, EMAX):
    xs = [x0]
    for _ in range(EMAX + 1): xs.append(T(xs[-1], s))
    stats = dict(rivals=0, runs0=0, runsd=0, runsd_long=0, maxd0={})
    for e in range(1, EMAX + 1):
        # rivals y with T^e y = xs[e], T^{e-1} y != xs[e-1]
        frontier = [p for p in preds(xs[e], s) if p != xs[e-1]]
        for _ in range(e - 1):
            frontier = [p for w in frontier for p in preds(w, s)]
        for y0 in frontier:
            if y0 == x0: continue
            ys = [y0]
            for _ in range(e): ys.append(T(ys[-1], s))
            assert ys[e] == xs[e] and all(ys[j] != xs[j] for j in range(e))
            Bx = [xs[j] & 1 for j in range(e)]; By = [ys[j] & 1 for j in range(e)]
            d = [sum(By[j:e]) - sum(Bx[j:e]) for j in range(e + 1)]
            z = [F(xs[j]) - F(3)**d[j] * ys[j] for j in range(e + 1)]
            assert d[e] == 0 and z[e] == 0
            for j in range(e):
                B, A = Bx[j], By[j]
                assert d[j+1] == d[j] + B - A
                assert 2*z[j+1] == 3**B * z[j] + s*(B - F(3)**d[j+1] * A)
                assert (z[j].numerator & 1) == (B ^ A)          # disagreement iff z odd
                if j == 0 or True:
                    px = F(1); py = F(1)
                    for i in range(j, e):
                        if Bx[i]: px *= 1 + F(s, 3*xs[i])
                        if By[i]: py *= 1 + F(s, 3*ys[i])
                    if j in (0, e//2): assert F(3)**d[j] * ys[j] / xs[j] == px / py
            inc = [d[j+1] - d[j] for j in range(e) if Bx[j] != By[j]]
            assert all(abs(i) == 1 for i in inc) and sum(inc) == -d[0]
            assert Bx[e-1] != By[e-1]                            # meeting step is a disagreement
            # runs
            j = 0
            while j < e:
                if Bx[j] != By[j]: j += 1; continue
                j0 = j
                while j < e and Bx[j] == By[j]: j += 1
                l = j - j0; dd = d[j0]; zz = z[j0]; sv = v2f(zz)
                if dd == 0:
                    stats['runs0'] += 1; assert l == sv, (l, sv)
                else:
                    stats['runsd'] += 1
                    v = v2(3**abs(dd) - 1)
                    if sv < v: assert l == sv
                    else:
                        t = l - v
                        if t >= 1:
                            stats['runsd_long'] += 1
                            m = 1 << K
                            # normalised: C(W)/3^a = sum_j B_j 2^j 3^{-(ones up to and incl j)};  divide target by 1
                            # condition: C/3^a == -z/(1-3^d) mod 2^(m-v); -z/(1-3^d) is 2-integral because v2(z) >= v
                            num = -zz / (s*(1 - F(3)**dd)); assert v2f(num) >= 0 or num == 0
                            tgt = mod2k(num)
                            acc = 0; a = 0; word = []
                            for i in range(t):
                                bit = ((tgt - acc) >> i) & 1
                                word.append(bit)
                                if bit: a += 1; acc = (acc + (1 << i) * pow(3, -a, m)) % m
                            assert word == Bx[j0:j0+t], (word, Bx[j0:j0+t])
            stats['rivals'] += 1
            stats['maxd0'][e] = max(stats['maxd0'].get(e, -999), d[0])
            if min(ys[:e]) >= min(xs[:e+1]) // 8:   # crude analogue of N156's low cutoff on rival heights
                stats.setdefault('maxd0h', {})
                stats['maxd0h'][e] = max(stats['maxd0h'].get(e, -999), d[0])
    return stats

for s in (+1, -1):
    tot = dict(rivals=0, runs0=0, runsd=0, runsd_long=0); md = {}; mh = {}
    for trial in range(6):
        x0 = random.getrandbits(60) | (1 << 59)
        st = check(x0, s, 24)
        for k_ in tot: tot[k_] += st[k_]
        for e, v in st['maxd0'].items(): md[e] = max(md.get(e, -999), v)
        for e, v in st.get('maxd0h', {}).items(): mh[e] = max(mh.get(e, -999), v)
    print(f"sign {'+' if s>0 else '-'}1: {tot['rivals']} genuine rivals (6 random 60-bit starts, first meeting e<=24): "
          f"rules (1)-(6) hold; d=0 runs {tot['runs0']}, d!=0 runs {tot['runsd']} (of which {tot['runsd_long']} exceed v and matched the forced word)")
    print("   max d_0 over all rivals by first-meeting lag e:", " ".join(f"{e}:{md[e]}" for e in sorted(md)))