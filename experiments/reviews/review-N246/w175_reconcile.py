"""Reconcile N246 ("one bit restores exact rounding") with W175 ("five bits needed").
Independent recomputation of W175's finite example, then the best possible one-bit
repair on the same 332 windows.  Integer arithmetic: numerator e*2^h.
"""
from collections import defaultdict

def step(y): return (3*y+1)//2 if y % 2 else y//2

x0, h = 63728127, 44
p = [x0]
while True:
    p.append(step(p[-1]))
    if p[-1] < x0: break
first = len(p)-1
print('first descent at step', first, 'value', p[-1])
p = p[:first]                      # dates 0..375 only
W = len(p)-h
U = 2**h
by = defaultdict(list)
for i in range(W):
    a = sum(t % 2 for t in p[i:i+h])
    by[a].append(U*p[i+h] - 3**a*p[i])      # = 2^h * e_i, exact
print('windows', W, 'counts', {a: len(v) for a, v in sorted(by.items())})

def best_k(vals, k):
    """max #values covered by k closed intervals of length U (one constant each, half-unit tol)"""
    v = sorted(vals); n = len(v)
    reach = [0]*n; j = 0
    for i in range(n):
        while j < n and v[j]-v[i] <= U: j += 1
        reach[i] = j                       # interval starting at v[i] covers v[i:j]
    # dp[t][i] = best using t intervals on suffix i
    prev = [0]*(n+1)
    for t in range(k):
        cur = [0]*(n+1)
        for i in range(n-1, -1, -1):
            cur[i] = max(cur[i+1], reach[i]-i + prev[reach[i]])
        prev = cur
    return prev[0]

def menu(vals):
    v = sorted(vals); c = 0; i = 0
    while i < len(v):
        c += 1; s = v[i]
        while i < len(v) and v[i] - s <= U: i += 1
    return c

hits1 = sum(best_k(v, 1) for v in by.values())
hits2 = sum(best_k(v, 2) for v in by.values())
hits4 = sum(best_k(v, 4) for v in by.values())
menus = {a: menu(v) for a, v in sorted(by.items())}
print('one constant per count: hits', hits1, 'misses', W-hits1)
print('one extra bit (2 constants per count, labels chosen after the fact): hits', hits2, 'misses', W-hits2)
print('two extra bits (4 constants per count): hits', hits4, 'misses', W-hits4)
print('menu sizes needed per count', menus, 'max', max(menus.values()))
for a in (27, 28):
    v = sorted(by[a])
    print('count', a, 'n', len(v), 'corrections range %.3f .. %.3f' % (v[0]/U, v[-1]/U), 'best single interval', best_k(v, 1))
# N246's mechanism on this path: pair each window with its slide partner (shifts i<j, same count);
# how far apart are the two corrections, relative to the spread of the type?
import statistics
pairs = 0; ratios = []
for s in range(W):
    if p[s+h] % 2 == 0: continue
    r = 0
    while s+h+r < len(p) and (p[s+r] % 2, p[s+h+r] % 2) == (0, 1): r += 1
    if s+h+r+1 >= len(p): continue
    key = f"{p[s+r]%2}{p[s+h+r]%2}"
    i, j = s + r - (key == '10'), s + r + 1
    if j+h >= len(p) or i < 0: continue
    ai = sum(t % 2 for t in p[i:i+h]); aj = sum(t % 2 for t in p[j:j+h])
    assert ai == aj
    ei = U*p[i+h]-3**ai*p[i]; ej = U*p[j+h]-3**aj*p[j]
    pairs += 1; ratios.append(abs(ej-ei)/U)
print('N246-type slide pairs on this path', pairs, 'median |E_j-E_i| = %.3f' % statistics.median(ratios),
      'max %.3f' % max(ratios), 'share > 1/2 unit: %.2f' % (sum(r > 0.5 for r in ratios)/pairs))
