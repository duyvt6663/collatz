#!/usr/bin/env python3
"""Exhaustive check of W121's parsing lemma and fixed-length count, and of W120's descent limits,
on all mark-free windows of n steps (n <= NMAX), on actual integers.

A window is the residue class of x0 mod 3*2^n (this fixes the n parities and the residue mod 3
of the first odd input, which is all a competitor test inside the window can depend on).
A date is marked if an odd input x_s is beaten (more odd inputs, same value, same time) at some
x_t with s < t <= n, t - s <= 52.  Mark-free windows are prefix-closed, so we grow them by DFS.

Usage: python3 markfree_dfs.py NMAX [1|-1]
"""
import sys, pickle
from collections import Counter
sys.setrecursionlimit(10000)
NMAX = int(sys.argv[1]); E_SIGN = int(sys.argv[2]) if len(sys.argv) > 2 else 1
D, E, R, _ = pickle.load(open(f"lists_{'plus' if E_SIGN==1 else 'minus'}.pkl", "rb"))
D, E, R = set(D), set(E), set(R)

def T(x):
    return (3 * x + E_SIGN) // 2 if x % 2 else x // 2

def reach(Y, n, need):
    if need <= 0: return True
    if n < need or Y % 3 == 0: return False
    for b in range(1, n - need + 2):
        num = (Y << b) - E_SIGN
        if num % 3: continue
        if reach(num // 3, n - b, need - 1): return True
    return False

def gaps_of(bits):
    """complete gap word from the first 1 to the last 1 (the incomplete final gap is dropped)"""
    ones = [i for i, b in enumerate(bits) if b]
    return tuple(ones[k + 1] - ones[k] for k in range(len(ones) - 1))

def parses(g):
    """W121 grammar: D0 1 (blocks) [exceptional run 1^k] Dfinal, blocks = R-run 1 | (E\\R)-run 1^8 | 1."""
    runs = [[]]
    for x in g:
        if x == 1: runs.append([])
        else: runs[-1].append(x)
    runs = [tuple(r) for r in runs]
    if any(x >= 5 for x in g): return False, "gap>=5"
    if len(runs) == 1: return runs[0] in D, "noone"
    if runs[0] not in D: return False, "D0"
    if runs[-1] not in D: return False, "Dfinal"
    mid = runs[1:-1]
    nonempty = [i for i, r in enumerate(mid) if r]
    if not nonempty: return True, "ok"
    if mid[nonempty[-1]] not in D: return False, "exc"
    for a, b in zip(nonempty, nonempty[1:]):
        w = mid[a]
        j = b - a          # number of 1s between w and the next nonempty middle run
        if w not in E: return False, "E"
        if j <= 7 and w not in R: return False, "R"
    return True, "ok"

counts = Counter(); strings = {}
bad = Counter(); examples = {}
w120 = {3: Counter(), 4: Counter()}
w120_unobs = {3: Counter(), 4: Counter()}

def descent_stats(bits):
    g = gaps_of(bits)
    ones = [i for i, b in enumerate(bits) if b]
    for k, x in enumerate(g):
        if x not in (3, 4): continue
        r = 0
        while k + 1 + r < len(g) and g[k + 1 + r] == 2: r += 1
        if k + 1 + r >= len(g) or g[k + 1 + r] != 1:
            continue   # next gap after the twos not observed as a 1 (or is a long gap)
        y = ones[k + 1 + r]           # date of y, which starts a gap of 1
        # observation: odd run from y up to the first even a, then two more steps
        p = 0
        while y + p < len(bits) and bits[y + p] == 1: p += 1
        a = y + p
        observed = a < len(bits) and a + 2 <= len(bits)
        (w120 if observed else w120_unobs)[x][r] += 1

def dfs(x0, n, xs):
    # xs = [x_0..x_n]; window bits are parities of x_0..x_{n-1}
    bits = [v % 2 for v in xs[:n]]
    counts[n] += 1
    strings.setdefault(n, set()).add(tuple(bits))
    ok, why = parses(gaps_of(bits))
    if not ok:
        bad[why] += 1; examples.setdefault(why, (x0, n, bits))
    if n == NMAX:
        descent_stats(bits)
        return
    for child in (x0, x0 + 3 * (1 << n)):
        ys = [child]
        for _ in range(n + 1): ys.append(T(ys[-1]))
        t = n + 1
        marked = False
        for s in range(max(0, t - 52), t):
            if ys[s] % 2 == 0: continue
            act = sum(v % 2 for v in ys[s:t])
            if reach(ys[t], t - s, act + 1):
                marked = True; break
        if not marked:
            dfs(child, n + 1, ys)

for x0 in (1, 2, 3):
    dfs(x0, 0, [x0])
print("sign", E_SIGN, "NMAX", NMAX)
t = 0.5785
for n in sorted(counts):
    s = len(strings[n])
    print(n, "classes", counts[n], "distinct strings", s, "bound 54*t^-n = %.1f" % (54 * t ** -n), "ratio %.3g" % (s / (54 * t ** -n)))
print("parse failures:", dict(bad), examples)
print("W120 (observed): after 3, twos before the first 1:", dict(w120[3]), " after 4:", dict(w120[4]))
print("W120 (y's run not observed through a+2):", dict(w120_unobs[3]), dict(w120_unobs[4]))
