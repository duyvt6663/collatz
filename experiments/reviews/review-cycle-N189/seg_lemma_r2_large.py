#!/usr/bin/env python3
"""Exhaustive worst case of W138 eq. (1) for r = 2 odd runs at larger L (3n+1 only).
Same residue formula as seg_lemma_check.py, with precomputed powers."""
import math, sys
for L in (64, 80, 96, 112, 144, 176, 208):
    M = 1 << L; inv3 = pow(3, -1, M)
    p2 = [pow(2, j, M) for j in range(L + 1)] ; p2[L] = 0
    i3 = [pow(inv3, a, M) for a in range(L + 1)]
    best = (-1, None)
    for s1 in range(L + 1):
        for e1 in range(s1 + 1, L + 1):
            a1 = e1 - s1
            base = p2[s1] - p2[e1] * i3[a1]
            # one run only
            x = (-base) % M or M
            d = L - math.log2(x)
            if d > best[0]: best = (d, ((s1, e1),))
            thr = M >> int(math.floor(best[0]))
            for s2 in range(e1 + 1, L):
                t = base + p2[s2] * i3[a1]
                for e2 in range(s2 + 1, L + 1):
                    x = (-(t - p2[e2] * i3[a1 + e2 - s2])) % M or M
                    if x < thr:
                        d = L - math.log2(x)
                        if d > best[0]:
                            best = (d, ((s1, e1), (s2, e2)))
                            thr = M >> int(math.floor(d))
    d, runs = best
    print(f'r=2 L={L}: worst deficit {d:.2f} = {d/L:.3f} L, L/h = {L/(L-d):.3f}, runs={runs}'); sys.stdout.flush()
