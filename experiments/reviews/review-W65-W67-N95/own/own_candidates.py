"""Own check 5: candidate tails against both tests.
 - Fibonacci tail (no AA; A = 1): the shift test at lags p = F_k bites (excluded as a fixed start).
 - The W57 record minima M_56 and M_58 (small starts realised for 57 and 59+ letters): both tests
   computed exactly at finite length; minimal rational recurrence order by exact rank over Q.
 - Random allowed tails for comparison.
Finite data only: no finite word can violate an asymptotic statement."""
import math, random, time
from fractions import Fraction
from own_core import *

t0 = time.time()
def letters_from_u(u, limit=400):
    """W57: F(u) = ceil(9u/8), digit d = 8F(u) - 9u must be 0 (A) or 1 (B), no AA. e = 1 - d."""
    e = []
    while len(e) < limit:
        F = -((-9 * u) // 8); d = 8 * F - 9 * u
        if d not in (0, 1) or (d == 0 and e and e[-1] == 1): break
        e.append(1 - d); u = F
    return e

def best_shift(e, Ks=(1, 2, 3, 4)):
    n = len(e); out = {}
    for K in Ks:
        best = None
        for p in range(1, n):
            for agree in (False, True):
                marks = [(e[i] == e[i + p]) if agree else (e[i] != e[i + p]) for i in range(n - p)]
                G = cost(marks, K)
                share = (n - p - G) / n
                if best is None or share > best[0]: best = (share, p, G, agree)
        out[K] = best
    return out

def min_rational_order(e):
    """Least r such that some nonzero rational c_0..c_r has sum_j c_j e_(i+j) = 0 for 0 <= i < n-r."""
    n = len(e)
    for r in range(0, n):
        rows = [[Fraction(e[i + j]) for j in range(r + 1)] for i in range(n - r)]
        # rank over Q
        rank = 0; cols = r + 1
        for c in range(cols):
            piv = next((i for i in range(rank, len(rows)) if rows[i][c] != 0), None)
            if piv is None: continue
            rows[rank], rows[piv] = rows[piv], rows[rank]
            for i in range(len(rows)):
                if i != rank and rows[i][c] != 0:
                    f = rows[i][c] / rows[rank][c]
                    rows[i] = [x - f * y for x, y in zip(rows[i], rows[rank])]
            rank += 1
        if rank < cols: return r
    return n

M56 = 1757005233341168997617774376331015505287
M58 = 20693163619743062435978042030089743254919
for name, u in (('M56', M56), ('M58', M58)):
    e = letters_from_u(u)
    n = len(e); R = residues(e)
    assert R == u + 1
    bs = best_shift(e)
    print(f'{name}: u = {u}, realises {n} letters, R_n = u+1, log8 R_n / n = {log8(R)/n:.4f}, '
          f'log9 R_n = {log9(R):.2f}, n log9 8 = {n*L98:.2f}')
    for K, (share, p, G, ag) in bs.items():
        print(f'    K={K}: largest uncovered share {share:.3f} (lag {p}, {"agreements" if ag else "mismatches"} covered, G={G});'
              f' implied n log9 8 - p - G = {n*L98 - p - G:.2f} vs log9 R_n {log9(R):.2f}')
    print(f'    least order of a rational recurrence across the whole word: {min_rational_order(e)} (n = {n})')

# heuristic: allowed words of length n number ~ phi^(n+2)/sqrt5; if residues were spread evenly the least
# would be ~ 8^n / phi^n, i.e. log8 M_n / n ~ 1 - log8 phi
phi = (1 + 5 ** 0.5) / 2
print(f'heuristic least residue exponent 1 - log8(phi) = {1 - math.log(phi, 8):.4f}; M56: {log8(M56+1)/56:.4f}, M58: {log8(M58+1)/58:.4f}')

# Fibonacci tail
f = [0]
while len(f) < 20000:
    f = [y for x in f for y in ((0, 1) if x == 0 else (0,))]
# the Fibonacci word 0100101001001... already has 1 isolated: no two adjacent 1s (no AA)
f = f[:20000]
assert not any(a and b for a, b in zip(f, f[1:]))
fib = [1, 2]
while fib[-1] < 5000: fib.append(fib[-1] + fib[-2])
R, allR = residues(f, every=True)
print('Fibonacci tail (A isolated): shift test at lag p = F_k, K = 1, on the longest prefix with G = 0')
for p in fib[4:]:
    n = p
    while n < len(f) and f[n] == f[n - p]: n += 1
    if n >= len(f): break
    # prefix [0, n) has period p
    bound = n * L98 - p
    print(f'    p={p}: prefix length n={n} (n/p={n/p:.3f}); uncovered share {(n-p)/n:.3f} > 0.0536; '
          f'theorem: log9 R_n >= {bound:.1f} - o(n); actual log9 R_n = {log9(allR[n-1]):.1f}')
print(f'    log8 R_n / n at n = 1000, 5000, 20000: {[round(log8(allR[n-1])/n, 5) for n in (1000, 5000, 20000)]}')

rng = random.Random(7)
vals = []
for _ in range(200):
    e = []
    for _ in range(57): e.append(0 if (e and e[-1]) else rng.getrandbits(1))
    vals.append(log8(residues(e)) / 57)
vals.sort()
print(f'200 random allowed 57-letter words: log8 R / n min {vals[0]:.4f}, median {vals[100]:.4f}')
print('time %.1fs' % (time.time() - t0))
