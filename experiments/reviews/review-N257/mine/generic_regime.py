#!/usr/bin/env python3
"""Refined generic test of N257 (5): restrict to the theorem's regime.
Configurations s<t<v with S_t = interp(S)+1 exactly, exact lower edge y_i >= B_i on [s,v]
(B = geometric interpolant through y_s, y_v), rising trend rho=(y_v/y_s)^(1/(v-s)) >= 1.05,
upper edge y_i <= 4 B_i off t. Tally sign of y_t - 3B_t against t-s, both signs.
Usage: python3 generic_regime.py [paths] [V]
"""
import random, sys
P = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
V = int(sys.argv[2]) if len(sys.argv) > 2 else 30
random.seed(7)
def bucket(d): return "1-2" if d <= 2 else "3-5" if d <= 5 else "6-9" if d <= 9 else ">=10"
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
                if 20 ** n * ys[v] < 21 ** n * ys[s]:      # need rho >= 1.05
                    continue
                ps = [ys[s] ** (v - i) * ys[v] ** (i - s) for i in range(s, v + 1)]
                if not all(ys[i] ** n >= ps[i - s] for i in range(s, v + 1)):
                    continue
                for t in range(s + 1, v):
                    if n * S[t] - ((v - t) * S[s] + (t - s) * S[v]) != n:
                        continue
                    if not all(ys[i] ** n <= 4 ** n * ps[i - s] for i in range(s, v + 1) if i != t):
                        continue
                    above = ys[t] ** n > 3 ** n * ps[t - s]
                    k = (bucket(t - s), above)
                    tally[k] = tally.get(k, 0) + 1
    print(f"sign {sign:+d}:")
    for b in ("1-2", "3-5", "6-9", ">=10"):
        a, na = tally.get((b, True), 0), tally.get((b, False), 0)
        print(f"   t-s {b:>5}: y_t>3B_t {a:6d}   y_t<=3B_t {na:6d}")
