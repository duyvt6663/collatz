"""Own check 1: residues, the encoding back to real Collatz paths, and W66 section 3 on the
W65 burst family, with the exact Subspace-theorem quantity and the eta-cover of W65.
Usage: python3 own_identity.py   (imports regions65 from ../verbatim only to cross-check lift())."""
import sys, math, random, time
sys.path.insert(0, '../verbatim')
from own_core import *
import regions65

t0 = time.time()
rng = random.Random(2026)

def allowed_random(n):
    e = []
    for _ in range(n):
        e.append(0 if (e and e[-1] == 1) else rng.getrandbits(1))
    return e

# (a) residues: digit lifting vs regions65.lift vs a modular inverse
ok = 0
words = [allowed_random(n) for n in (5, 17, 64, 200, 1000) for _ in range(40)]
words += [burst_word(1 << k, c)[0] for k in (12, 14) for c in (True, False)]
pre = []
for a in (4, 8, 16, 32):
    pre += stage67(a); words.append(list(pre))
for e in words:
    R = residues(e)
    assert R == regions65.lift(e)
    M = 8 ** len(e)
    assert R == Dnum(e) * pow(9, -len(e), M) % M
    v = orbit(R, e)            # integral replay
    ok += 1
print('(a) residues agree (lifting, lift(), inverse of 9^n) on', ok, 'words')

# own burst schedule has the same free groups as regions65.tail
for n in (1 << 12, 1 << 14):
    e, fg = burst_word(n, True)
    fr = [g for g in range(n // 4) if g >= 64 and (lambda q: g % (1 << (q - 6)) < (q * q + 63) // 64)(g.bit_length() - 1)]
    assert fg == fr
print('(a) own burst schedule = regions65 schedule (free groups) for n = 2^12, 2^14')

# (b) encoding back to real 3x+1 and 3x-1 paths
cnt = 0
for e in [allowed_random(n) for n in (10, 30, 60) for _ in range(50)] + [burst_word(256, True)[0][:60]]:
    R = residues(e)
    if R < 4: continue
    assert collatz_check(['A' if x else 'B' for x in e], 2 * R - 7, plus=True)
    cnt += 1
print('(b) 3x+1: x = 2 R_n - 7 follows the n letters (A=110 when e=1) for', cnt, 'words')
cnt = 0
for e in [allowed_random(n) for n in (10, 30, 60) for _ in range(50)]:
    c = [1 - x for x in e]          # mirror letters: A is c = 0, so no AA = no two zeros
    y = residues(c)
    assert collatz_check(['A' if x == 0 else 'B' for x in c], 2 * y + 5, plus=False)
    cnt += 1
print('(b) 3x-1: x = 2 R_n + 5 follows the mirrored letters for', cnt, 'words')
for n in (1, 10, 100):
    assert residues([1] * n) == 1 and residues([0] * n) == 0
assert collatz_check(['B'] * 30, 7, plus=False)
print('(b) mirror: all-B (c = 1...) has R_n = 1 at every n, x = 7, the cycle 7 -> 10 -> 5 -> 7')
print('(b) 3x+1: all-A (e = 1...) has R_n = 1 (x = -5), all-B has R_n = 0 (x = -7): the negative cycle')

# (c) W66 section 3 on the burst family, lag p = 2
def section3(e, p, intervals_orig):
    n = len(e); t = math.isqrt(n); m = n - p - t
    need = {t, t + p, n - p, n}
    R = residues(e); st = {}; v = R
    for j, x in enumerate(e):
        if j in need: st[j] = v
        v = (9 * v - x) // 8
    st[n] = v
    z0 = st[t + p] - st[t]; zm = st[n] - st[n - p]
    f = [e[t + i + p] - e[t + i] for i in range(m)]
    iv = []
    for a, b in intervals_orig:
        a, b = max(a, t) - t, min(b, n - p) - t
        if a < b: iv.append((a, b))
    iv.sort(); mg = []
    for a, b in iv:
        if mg and a <= mg[-1][1]: mg[-1] = (mg[-1][0], max(b, mg[-1][1]))
        else: mg.append((a, b))
    covered = set()
    for a, b in mg: covered.update(range(a, b))
    assert all(i in covered for i in range(m) if f[i])
    G = sum(b - a for a, b in mg)
    X0 = 9 ** m * z0; Xs = []
    for a, b in mg:
        Dj = Dnum(f[a:b]); l = b - a
        assert abs(Dj) <= 9 ** l - 8 ** l
        if Dj: Xs.append((8 ** a * 9 ** (m - b) * Dj, Dj))
    assert X0 - sum(X for X, _ in Xs) == 8 ** m * zm
    assert all(abs(X) * z0 <= X0 for X, _ in Xs)
    z3 = z0
    while z3 % 3 == 0: z3 //= 3
    lhs = log9(z3) + sum(log9(coprime6(Dj)) for _, Dj in Xs) - m * L98
    rhs = log9(2 * R) + p + t + G - n * L98
    assert lhs <= rhs + 1e-9
    return R, G, len(Xs), lhs, rhs, (v - 1) // 8 <= z0

def eta_cover(e, free, eta, p):
    n = len(e); start = math.ceil(eta * n)
    iv = [(0, start)]
    runs = []
    for g in free:
        if runs and g == runs[-1][1]: runs[-1][1] = g + 1
        else: runs.append([g, g + 1])
    for g0, g1 in runs:
        a, b = max(4 * g0 - 2, start), min(4 * g1, n - p)
        if a < b: iv.append((a, b))
    marks = [e[i] != e[i + p] for i in range(n - p)]
    cov = [False] * (n - p)
    for a, b in iv:
        for i in range(a, min(b, n - p)): cov[i] = True
    assert all(cov[i] for i in range(n - p) if marks[i])
    return iv, marks

print('(c) W66 section 3 on burst words, lag 2; columns: n eta K G/n  (log9 R+p+G)/n  log9 S  log9 bound')
for k in (14, 16):
    n = 1 << k
    e, free = burst_word(n, True)
    for eta in (1 / 4, 1 / 16):
        iv, marks = eta_cover(e, free, eta, 2)
        K = len(iv)
        R, G, r, lhs, rhs, ok3 = section3(e, 2, iv)
        Gopt = cost(marks, K)
        print(f'   n={n} eta={eta:.4f} K={K} eta-cover G/n={sum(b-a for a,b in iv)/n:.4f} optimal G/n={Gopt/n:.4f}'
              f'  (log9R+2+Gopt)/n={(log9(R)+2+Gopt)/n:.4f} >= {L98:.4f}?  aux={r} log9S={lhs:.1f} <= log9bound={rhs:.1f}')
print('(c) log_8 R_n / n for these words:', [round(log8(residues(burst_word(1 << k, True)[0])) / (1 << k), 6) for k in (10, 12, 14, 16)])
print('time %.1fs' % (time.time() - t0))
