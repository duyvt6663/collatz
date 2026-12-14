#!/usr/bin/env python3
"""(1) Is W121's boundary allowance needed?  Count mark-free windows whose last nonempty middle run
(followed only by 1s and the final run) is outside R or outside E.
(2) Sign test: the 3n-1 cycles have no marks at all (mark-free windows of every length), so the
density argument for them fails only at 'distinct starts'."""
import sys
from collections import Counter
src = open("markfree_dfs.py").read()
NMAX = int(sys.argv[1]); sys.argv = ["x", str(NMAX), "1"]
pre = src.split("counts = Counter()")[0]
exec(pre)
stat = Counter()
def classify(g):
    runs = [[]]
    for x in g:
        if x == 1: runs.append([])
        else: runs[-1].append(x)
    runs = [tuple(r) for r in runs]
    if len(runs) < 3: return
    mid = runs[1:-1]
    ne = [i for i, r in enumerate(mid) if r]
    if not ne: return
    w = mid[ne[-1]]
    stat["windows with an exceptional run"] += 1
    if w not in E: stat["exceptional run not in E"] += 1
    elif w not in R: stat["exceptional run in E but not in R"] += 1
def dfs2(x0, n, xs):
    bits = [v % 2 for v in xs[:n]]
    if n == NMAX:
        classify(gaps_of(bits)); return
    for child in (x0, x0 + 3 * (1 << n)):
        ys = [child]
        for _ in range(n + 1): ys.append(T(ys[-1]))
        t = n + 1
        if any(ys[s] % 2 and reach(ys[t], t - s, sum(v % 2 for v in ys[s:t]) + 1) for s in range(max(0, t - 52), t)):
            continue
        dfs2(child, n + 1, ys)
for x0 in (1, 2, 3): dfs2(x0, 0, [x0])
print("n", NMAX, dict(stat))

def marks_on_orbit(x, n, e):
    Tm = lambda v: (3 * v + e) // 2 if v % 2 else v // 2
    def reach_e(Y, m, need):
        if need <= 0: return True
        if m < need or Y % 3 == 0: return False
        for b in range(1, m - need + 2):
            num = (Y << b) - e
            if num % 3: continue
            if reach_e(num // 3, m - b, need - 1): return True
        return False
    xs = [x]
    for _ in range(n): xs.append(Tm(xs[-1]))
    cnt = 0
    for s in range(n):
        if xs[s] % 2 == 0: continue
        for t in range(s + 1, min(n, s + 52) + 1):
            if reach_e(xs[t], t - s, sum(v % 2 for v in xs[s:t]) + 1):
                cnt += 1; break
    return cnt
for e, x in [(-1, 1), (-1, 5), (-1, 17), (1, 1)]:
    print("map 3n%+d start %d: marks in the first 120 steps (improvements up to 52 steps): %d" % (e, x, marks_on_orbit(x, 120, e)))
