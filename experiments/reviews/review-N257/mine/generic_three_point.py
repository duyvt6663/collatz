#!/usr/bin/env python3
"""Generic three-point test of N257 (5) on random real paths, both signs.
For s<t<v<=V with S_t = interp(S)+1 exactly (upper choice at t against the
line through the counts at s and v), compare y_t with 3*B_t, where B is the
geometric interpolant through y_s and y_v; record whether the exact lower
edge y_i >= B_i holds on [s,v]. All comparisons are exact integer powers.
Usage: python3 generic_three_point.py [paths] [V]
"""
import random, sys
P = int(sys.argv[1]) if len(sys.argv) > 1 else 150
V = int(sys.argv[2]) if len(sys.argv) > 2 else 40
random.seed(20261214)
for sign in (1, -1):
    tally = {}  # (lower_edge_holds, y_t > 3B_t) -> count
    for _ in range(P):
        y = random.getrandbits(64) | (1 << 63)
        ys, S = [y], [0]
        for j in range(V):
            b = ys[-1] & 1
            S.append(S[-1] + b)
            ys.append((3 * ys[-1] + sign) // 2 if b else ys[-1] // 2)
        for s in range(V):
            for v in range(s + 2, V + 1):
                n = v - s
                ps = [ys[s] ** (v - i) * ys[v] ** (i - s) for i in range(s, v + 1)]  # B_i^n
                low = all(ys[i] ** n >= ps[i - s] for i in range(s, v + 1))
                for t in range(s + 1, v):
                    if n * S[t] - ((v - t) * S[s] + (t - s) * S[v]) != n:
                        continue
                    above = ys[t] ** n > 3 ** n * ps[t - s]
                    tally[(low, above)] = tally.get((low, above), 0) + 1
    print(f"sign {sign:+d}:", {f"lower_edge={k[0]}, y_t>3B_t={k[1]}": c for k, c in sorted(tally.items())})
