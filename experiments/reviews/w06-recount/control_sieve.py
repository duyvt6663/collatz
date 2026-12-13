#!/usr/bin/env python3
"""3n-1 control for the W06 sieve (reviewer B).
(a) Residue sieve for the shortcut map U(x) = x/2, (3x-1)/2: forward words use the same slope rule; reverse moves
    are 2x and (2x+1)/3, value (2^s m + c)/3^k.  Compare survivor counts with the 3n+1 sieve.
(b) Exact (non-residue) depth-20 filters on the actual 3n-1 cycle minima 5 and 17 (least elements of their basins).
"""
import sieve

def backward_minus(S):
    a, M, words, kmax, dead_plus = sieve.backward(S)
    dead = bytearray(M); dead[0::3] = b"\x01" * len(range(0, M, 3))
    stack = [(0, 0, 0)]
    while stack:
        s, k, c = stack.pop()
        if s == S: continue
        for (s2, k2, c2) in ((s + 1, k, 2 * c), (s + 1, k + 1, 2 * c + 3 ** k)):
            if 2 ** s2 < 3 ** k2:
                q, q1 = 3 ** k2, 3 ** (k2 + 1)
                keep = (-c2 * pow(2, -s2, q1)) % q1     # 2^s m + c == 0 mod 3^(k+1)
                for t in range(3):
                    b = keep % q + t * q
                    if b != keep: dead[b::q1] = b"\x01" * len(range(b, M, q1))
            else:
                stack.append((s2, k2, c2))
    neg_match = all(dead[r] == dead_plus[(-r) % M] for r in range(M))
    return M - sum(dead), M, neg_match

def U(x, sg): return x // 2 if x % 2 == 0 else (3 * x + sg) // 2

def exact_filters(m, sg, S=20):
    x, fwd = m, []
    for _ in range(S):
        x = U(x, sg); fwd.append(x)
    below = [v for v in fwd if v < m]
    found = []
    def dfs(y, d):
        if y < m:
            if y % 3: found.append(y)
            return
        if y % 3 == 0 or d == S: return
        dfs(2 * y, d + 1)
        if (2 * y - sg) % 3 == 0: dfs((2 * y - sg) // 3, d + 1)   # preimage of the odd step
    dfs(2 * m, 1)
    if (2 * m - sg) % 3 == 0 and (2 * m - sg) // 3 != m: dfs((2 * m - sg) // 3, 1)
    return below, sorted(set(found))[:5]

for S in (8, 20):
    print("depth", S, "3n+1 forward", sieve.forward_count(S), "| 3n-1 backward survivors/modulus, equals negated 3n+1 set:", backward_minus(S),
          "| 3n+1 backward survivors:", sieve.backward(S)[0])
for m in (5, 17):
    print("3n-1 exact depth-20 filters on m =", m, ": forward values below m", exact_filters(m, -1)[0], "; coprime predecessors below m", exact_filters(m, -1)[1])
print("3n+1 exact depth-20 filters on m = 1:", exact_filters(1, 1))
