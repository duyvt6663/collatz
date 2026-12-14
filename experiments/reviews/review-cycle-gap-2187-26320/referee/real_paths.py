"""Referee's real-scale test of the window set-up (row A, D = 2187*2^60), plus rule.

For random odd x0 at the size of D*2^h0, follow 49 odd steps of 3x+1 and check, with the TRUE phase of x0:
  * the height sandwich h_j + r_j - 2E <= log2(x_j/D) <= h_j + r_j and h_j >= 0 (when all x_j >= D),
  * the word is legal: 0 <= h_{j+1} < h_j + f_{j+1} - f_j,
  * X = x0/2^(h0+d) lies in the referee's [lo, hi] for the cell containing q*r0,
  * the floored residue identity: -(X + sum floor(I_j 2^(f_j-h_j-d)) + 2^(39-H)) mod 2^(40-H) lies in [0, n),
  * every price c_j(h_j) <= S * 2^(-r_j) * (1 - 2^(-h_j)), and the window cost c >= 0.
Also the same identity for the MINUS rule fails, showing the residue step is sign-specific.
"""
import random
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
import ref_tables as rt
getcontext().prec = 90
random.seed(20261214)
R = rt.ROWS['A']; p, q, C = R['p'], R['q'], R['C']
n, S = 49, 4096; V = 2**60; D = C * V
T = R['rate'] * (n + 1) * S // 100000; slope = 696; top = (T - 1) // slope
ln2 = Decimal(2).ln()
eta = p * rt.LN2[1] - q * rt.LN3[0] + Fr(q, 3 * 2075 * V - 1)
E = Decimal(eta.numerator) / Decimal(eta.denominator) / ln2
cuts = sorted({(-j * p) % q for j in range(n + 1)}) + [q]
table = rt.build('A').split('\n')
cellinfo = {}
line = 1
for cell in range(len(cuts) - 1):
    z, w, lo, hi = map(int, table[line].split()); line += 1
    f = list(map(int, table[line].split())); line += 1
    prices = [list(map(int, table[line + j].split())) for j in range(n + 1)]; line += n + 1
    line += n
    cellinfo[z] = (w, lo, hi, f, prices)
inv = [pow(3, -(j + 1), 1 << 128) for j in range(n)]
def log2(x): return Decimal(x).ln() / ln2
def step(x, sign):
    y = 3 * x + sign; a = (y & -y).bit_length() - 1; return a, y >> a
stats = dict(tested=0, skipped_below_D=0, sandwich=0, legal=0, interval=0, residue_plus=0, price=0, cost_nonneg=0, minus_identity_fail=0, cheap=0)
for trial in range(3000):
    h0want = random.randint(5, 44)
    x0 = random.randrange(D << h0want, D << (h0want + 1)) | 1
    y0 = log2(Fr(x0, D).numerator) - log2(Fr(x0, D).denominator) + E
    h0 = int(y0); r0 = y0 - h0
    qr0 = r0 * q
    z = max(c for c in cuts[:-1] if c <= qr0)
    w, lo, hi, f, prices = cellinfo[z]
    xs = [x0]; s = [0]; x = x0
    for j in range(n):
        a, x = step(x, 1); xs.append(x); s.append(s[-1] + a)
    if min(xs) < D:
        stats['skipped_below_D'] += 1; continue
    stats['tested'] += 1
    h = [f[j] + h0 - s[j] for j in range(n + 1)]
    ok = all(v >= 0 for v in h)
    for j in range(n + 1):
        yj = y0 + Decimal(j * p) / Decimal(q)
        rj = yj - int(yj)
        assert int(yj) - s[j] == h[j]
        lg = log2(xs[j]) - log2(D)
        ok &= (h[j] + rj - 2 * E <= lg <= h[j] + rj)
        price = prices[j][min(h[j], 15)] if h[j] < 16 else prices[j][15]
        ok_p = price <= S * (Decimal(2) ** (-rj)) * (1 - Decimal(2) ** (-h[j]))
        stats['price'] += ok_p
    stats['sandwich'] += ok
    stats['legal'] += all(0 <= h[j + 1] < h[j] + f[j + 1] - f[j] for j in range(n))
    d = f[n] + 1 - 40
    X = Fr(x0, 2 ** (h0 + d)) if h0 + d >= 0 else Fr(x0 * 2 ** (-(h0 + d)))
    stats['interval'] += (lo <= X <= hi)
    H = h[n]
    def ident(sign):
        tot = X + 2 ** (39 - H)
        for j in range(n):
            e = f[j] - h[j] - d
            v = (inv[j] << e) if e >= 0 else (inv[j] >> (-e))
            tot += sign * v
        m = 2 ** (40 - H)
        return (-tot) % m
    stats['residue_plus'] += (0 <= ident(1) < n)
    cost = min(T, slope * h0) - min(T, slope * H) + sum(prices[j][min(h[j], 15)] for j in range(n + 1))
    stats['cost_nonneg'] += cost >= 0
    stats['cheap'] += cost < T
    # minus rule from the same start: its genuine word satisfies the MINUS identity,
    # and the plus-sign identity (the one count.cpp uses) generally fails on it.
    xm = x0; sm = [0]; xsm = [x0]
    for j in range(n):
        a, xm = step(xm, -1); sm.append(sm[-1] + a); xsm.append(xm)
    hm = [f[j] + h0 - sm[j] for j in range(n + 1)]
    if min(xsm) >= D and min(hm) >= 0:
        Hm = hm[n]; m = 2 ** (40 - Hm)
        totp = X + 2 ** (39 - Hm); totm = X + 2 ** (39 - Hm)
        for j in range(n):
            e = f[j] - hm[j] - d
            v = (inv[j] << e) if e >= 0 else (inv[j] >> (-e))
            totp += v; totm -= v
        stats['minus_tested'] = stats.get('minus_tested', 0) + 1
        stats['minus_identity_holds'] = stats.get('minus_identity_holds', 0) + (0 <= totm % m < n)
        stats['minus_word_passes_plus_test'] = stats.get('minus_word_passes_plus_test', 0) + (0 <= (-totp) % m < n)
print(stats)
print('prices checked per tested window:', n + 1)
