"""Own check 3 (W67): common denominator of interleaved periods, the one-block bound
v >= 8^l / Q, the residue profile along the stage sequence, and W47 window counts.
States are built with exact Fractions from the infinite-sum formula, not from controls()."""
import time, math
from fractions import Fraction
from own_core import *

t0 = time.time()
def periodic_states(comp, p):
    """x_i = D(rotation_i)/(9^p - 8^p) for a p-periodic 0/1 sequence comp (length a multiple of p)."""
    den = 9 ** p - 8 ** p
    return [Fraction(Dnum([comp[(i + j) % p] for j in range(p)]), den) for i in range(len(comp))]

for a in (4, 8, 16):
    b = a + 1
    w = stage67(a)
    x = [c if i % 8 < 4 else 0 for i, c in enumerate(w)]
    y = [c if i % 8 >= 4 else 0 for i, c in enumerate(w)]
    assert all(x[i] == x[i % (8 * a)] for i in range(len(w))) and all(y[i] == y[i % (8 * b)] for i in range(len(w)))
    assert all(xx + yy == ww for xx, yy, ww in zip(x, y, w)) and not any(xx and yy for xx, yy in zip(x, y))
    sx = periodic_states(x, 8 * a); sy = periodic_states(y, 8 * b)
    s = [p + q for p, q in zip(sx, sy)]
    Q = 1
    for q in s: Q = Q * q.denominator // math.gcd(Q, q.denominator)
    assert all(0 <= q <= 1 for q in s)
    for i in range(len(w) - 1):
        assert 8 * s[i + 1] == 9 * s[i] - w[i]
    assert (9 ** (8 * a) - 8 ** (8 * a)) * (9 ** (8 * b) - 8 ** (8 * b)) % Q == 0
    # one-block bound on the stage, on every 7th rotation, and on truncations
    worst = None
    for start in range(0, len(w), 7):
        for L in (len(w) - start, (len(w) - start) // 2 + 1):
            ww = w[start:start + L]
            R = residues(ww)
            if R < 2: continue
            assert Q * R >= 8 ** len(ww), (a, start, L)
            slack = log8(Q * R) - len(ww)
            worst = slack if worst is None else min(worst, slack)
    print(f'a={a}: stage length {len(w)}, log8 Q = {log8(Q):.1f} (bound 16a+8 log8 9 = {(16*a+8)*math.log(9,8):.1f}),'
          f' states in [0,1], recurrence exact, Q*R >= 8^l on all tested rotations/truncations (min slack {worst:.2f} octal digits)')

# residue profile along the stage sequence through a = 64 (n = 44640)
e = []
for a in (4, 8, 16, 32, 64): e += stage67(a)
R, allR = residues(e, every=True)
def profile(allR, cuts):
    out = []
    for lo, hi in cuts:
        worst = min(log8(allR[n - 1]) / n for n in range(lo, hi + 1))
        deficit = max(n - (allR[n - 1].bit_length() + 2) // 3 for n in range(lo, hi + 1))
        out.append((lo, hi, round(worst, 5), deficit))
    return out
print('W67 word: (n range, min log8 R_n / n, max octal-digit deficit n - len8(R_n))')
for row in profile(allR, [(100, 736), (737, 2912), (2913, 11360), (11361, 44640)]): print('  ', row)
eb, _ = burst_word(1 << 15, True)
_, allB = residues(eb, every=True)
print('W65 burst word (seed 65):')
for row in profile(allB, [(100, 1024), (1025, 4096), (4097, 16384), (16385, 32768)]): print('  ', row)

# W47 window counts: windows of length m starting at 0..18m, min disagreements and agreements over pairs
def window_stats(e, m):
    starts = range(0, 18 * m + 1)
    W = []
    bits = int(''.join(map(str, reversed(e[:19 * m + 1]))), 2)
    mask = (1 << m) - 1
    for s in starts: W.append((bits >> s) & mask)
    md = ma = m
    for i in range(len(W)):
        wi = W[i]
        for j in range(i + 1, len(W)):
            d = (wi ^ W[j]).bit_count()
            if d < md: md = d
            if m - d < ma: ma = m - d
    return md, ma
print('W47 windows (length m, starts 0..18m): min disagreements, min agreements over all pairs')
e67 = []
for a in (4, 8, 16, 32, 64): e67 += stage67(a)
for m in (32, 64, 128):
    print(f'   m={m}: burst word {window_stats(burst_word(1 << 15, True)[0], m)}   W67 word {window_stats(e67, m)}')
print('time %.1fs' % (time.time() - t0))
