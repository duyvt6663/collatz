#!/usr/bin/env python3
"""Reflected three-point test: the mirror of N257 (5) with the edges swapped.
Configurations s<t<v with S_t = interp(S) - 1 exactly (lower choice at t between two
upper choices), exact UPPER edge y_i <= 3 B_i on [s,v] where B is the geometric
interpolant through y_s/3 and y_v/3 (so y_s = 3B_s, y_v = 3B_v), rising rho >= 1.05,
lower edge y_i >= B_i/2 off t. Tally whether y_t < B_t (dips below the lower edge), by t-s.
Usage: python3 reflected_regime.py [paths] [V]
"""
import random, sys
P = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
V = int(sys.argv[2]) if len(sys.argv) > 2 else 30
random.seed(7)
for sign in (1, -1):
    tally = {}
    for _ in range(P):
        y = random.getrandbits(64) | (1 << 63)
        ys, S = [y], [0]
        for j in range(V):
            b = ys[-1] & 1
            S.append(S[-1] + b)
            ys.append((3 * ys[-1] + sign) // 2 if b else ys[-1] // 2)
        for s in range(V):
            for v in range(s + 3, V + 1):
                n = v - s
                if 20 ** n * ys[v] < 21 ** n * ys[s]:
                    continue
                ps = [ys[s] ** (v - i) * ys[v] ** (i - s) for i in range(s, v + 1)]  # (3B_i)^n
                if not all(ys[i] ** n <= ps[i - s] for i in range(s, v + 1)):
                    continue
                for t in range(s + 1, v):
                    if n * S[t] - ((v - t) * S[s] + (t - s) * S[v]) != -n:
                        continue
                    if not all((6 * ys[i]) ** n >= ps[i - s] for i in range(s, v + 1) if i != t):
                        continue
                    k = ("1-2" if t - s <= 2 else "3-5" if t - s <= 5 else "6-9" if t - s <= 9 else ">=10",
                         (3 * ys[t]) ** n < ps[t - s])
                    tally[k] = tally.get(k, 0) + 1
    print(f"sign {sign:+d}:")
    for b in ("1-2", "3-5", "6-9", ">=10"):
        print(f"   t-s {b:>5}: y_t<B_t {tally.get((b, True), 0):6d}   y_t>=B_t {tally.get((b, False), 0):6d}")
