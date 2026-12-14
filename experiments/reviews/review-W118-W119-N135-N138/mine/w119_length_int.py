"""Independent check of W119's run-length limits (22 complete gaps; 21 with one more step).

Unlike the author's script (residues mod 3^m and a prefix/suffix closure), this builds an actual
odd seed for every gap word over {2,3,4} and each of the three lift classes, follows it to its
endpoint X, and tests EVERY odd start of the word against X with an exact search over real
integers for an inverse path that has one more odd step in the same time.
Small cases are cross-checked against full inverse trees.
"""
import sys
from collections import Counter
sys.setrecursionlimit(10000)
e = int(sys.argv[1]) if len(sys.argv) > 1 else 1

def T(x): return (3*x+e)//2 if x % 2 else x//2

def seed_for(bits):
    x0 = 0
    for i, b in enumerate(bits):
        for cand in (x0, x0 + (1 << i)):
            y = cand if cand > 0 else cand + (1 << (len(bits)+1))
            for _ in range(i): y = T(y)
            if y % 2 == b: x0 = cand; break
        else: raise AssertionError
    return x0

def bits_of(w):
    out = []
    for g in w: out += [1]+[0]*(g-1)
    return out + [1]                     # the state after the last gap is odd

def more_odd(Y, steps, m):
    """is there an inverse path into Y of at most 'steps' steps with m odd inputs?"""
    if m == 0: return True
    if Y % 3 == 0: return False
    j = 0
    while j + m <= steps:
        Z = Y << j
        if (2*Z - e) % 3 == 0:
            P = (2*Z - e)//3
            if P > 0 and P % 2 == 1 and more_odd(P, steps-j-1, m-1): return True
        j += 1
    return False

def all_win(seed, w, extra=0):
    x = [seed]
    n = sum(w) + extra
    for _ in range(n): x.append(T(x[-1]))
    X = x[n]
    starts = [sum(w[:i]) for i in range(len(w))]
    odd_after = lambda p: sum(v % 2 for v in x[p:n])
    return all(not more_odd(X, n-p, odd_after(p)+1) for p in starts)

def full_tree_all_win(seed, w):
    x = [seed]; n = sum(w)
    for _ in range(n): x.append(T(x[-1]))
    level = {x[n]: 0}; best = [0]
    for _ in range(n):
        nxt = {}
        for y, c in level.items():
            nxt[2*y] = c
            if (2*y-e) % 3 == 0 and ((2*y-e)//3) % 2 and (2*y-e)//3 > 0: nxt[(2*y-e)//3] = c+1
        level = nxt; best.append(max(level.values()))
    for i in range(len(w)):
        p = sum(w[:i])
        if best[n-p] > sum(v % 2 for v in x[p:n]): return False
    return True

def seeds(w):
    b = bits_of(w); s0 = seed_for(b)
    out = []
    for t in range(3):
        s = s0 + (t << len(b))
        if s <= 0: s += 3 << len(b)
        out.append(s)
    return out

level = [((), None)]
sizes = []
survivors = {}
checked_tree = 0
k = 0
frontier = {(): None}
while True:
    k += 1
    nxt = {}
    for w in frontier:
        for g in (2, 3, 4):
            u = w + (g,)
            for idx, s in enumerate(seeds(u)):
                ok = all_win(s, u)
                if k <= 7:
                    assert ok == full_tree_all_win(s, u), (u, s)
                    checked_tree += 1
                if ok: nxt.setdefault(u, []).append(s)
    total = sum(len(v) for v in nxt.values())
    sizes.append(total)
    if not nxt: break
    survivors[k] = nxt
    frontier = nxt
print('sign', e, 'survivor (word, class) counts by length:', sizes)
print('cross-checked against full inverse trees:', checked_tree)
K = max(survivors)
print('longest:', K, 'survivors there:', sum(len(v) for v in survivors[K].values()))
for w, ss in sorted(survivors[K].items()):
    print('  ', ''.join(map(str, w)), [all_win(s, w, extra=1) for s in ss])
# one more observed step after the stretch
for L in (K, K-1):
    keep = sum(all_win(s, w, extra=1) for w, ss in survivors[L].items() for s in ss)
    print('length', L, 'survivors that stay winning with one more step:', keep)
# longest run of twos after the last long gap, by the long gap's length
tail = Counter()
for L, d in survivors.items():
    for w in d:
        longs = [i for i, g in enumerate(w) if g >= 3]
        if longs and all(g == 2 for g in w[longs[-1]+1:]):
            gl = w[longs[-1]]
            tail[gl] = max(tail[gl], len(w)-longs[-1]-1)
print('max twos after a final long gap (incomplete runs allowed):', dict(tail))
