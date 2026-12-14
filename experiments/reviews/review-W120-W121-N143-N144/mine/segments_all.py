#!/usr/bin/env python3
"""All residue classes x0 mod 3*2^n (n = NMAX): compute every mark certified inside the window,
cut the complete-gap word at marked gaps, and check that each unmarked segment parses by W121's
grammar.  Also check the description weight claim t^n 2^(-d b) is attained by the parse.
Usage: python3 segments_all.py NMAX [1|-1]"""
import sys, pickle
from collections import Counter
sys.setrecursionlimit(10000)
NMAX = int(sys.argv[1]); E_SIGN = int(sys.argv[2]) if len(sys.argv) > 2 else 1
D, E, R, _ = pickle.load(open(f"lists_{'plus' if E_SIGN==1 else 'minus'}.pkl", "rb"))
D, E, R = set(D), set(E), set(R)
exec(open("markfree_dfs.py").read().split("counts = Counter()")[0].split("D, E, R = set(D)")[1].split("\n",1)[1])
n = NMAX
stats = Counter(); badex = {}
for x0 in range(1, 3 * (1 << n) + 1):
    xs = [x0]
    for _ in range(n): xs.append(T(xs[-1]))
    bits = [v % 2 for v in xs[:n]]
    marked = set()
    for s in range(n):
        if bits[s] == 0: continue
        act = 0
        for t in range(s + 1, min(n, s + 52) + 1):
            act += xs[t - 1] % 2
            if reach(xs[t], t - s, act + 1):
                marked.add(s); break
    ones = [i for i, b in enumerate(bits) if b]
    # complete gaps: from ones[k] to ones[k+1]; the gap is marked if its start is marked
    segs = [[]]
    for k in range(len(ones) - 1):
        if ones[k] in marked:
            segs.append([])
        else:
            segs[-1].append(ones[k + 1] - ones[k])
    for sgm in segs:
        ok, why = parses(tuple(sgm))
        stats[why if not ok else "ok"] += 1
        if not ok: badex.setdefault(why, (x0, bits, sorted(marked), sgm))
    stats["marks"] += len(marked)
print("sign", E_SIGN, "n", n, "classes", 3 << n, dict(stats), badex)
