"""Joint past+future survival H* (the test W264 proposes), for gap 2 and gap 4 pairs with odd x<=N, d<=30.
H* = largest H such that for every date s<=H (aligned, s=0 is X_d vs U_0):
  X_k >= y and no u<y reaches X_k in < k steps (1<=k<=d+H);
  U_s >= y for 1<=s<=H, and no u<y reaches U_s in < s+d steps (0<=s<=H).
These are the finite consequences of N331's record identities. BFS depth capped at DEPTH."""
import sys
from collections import Counter
from common import T, path
from w263_check import exact_first

DEPTH = 30


def H_star(x, y, d, Hmax=200):
    X = path(x, d+Hmax+1); U = path(y, Hmax+1)
    for k in range(1, d+1):
        if X[k] < y or exact_first(X[k], y, min(k-1, DEPTH)) is not None:
            return -1
    for s in range(0, Hmax+1):
        k = d+s
        if s > 0 and (X[k] < y or exact_first(X[k], y, min(k-1, DEPTH)) is not None):
            return s-1
        if (s > 0 and U[s] < y) or exact_first(U[s], y, min(s+d-1, DEPTH)) is not None:
            return s-1
        if X[k] == U[s]:
            return ('met', s)
    return Hmax


N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
res = {2: Counter(), 4: Counter()}
best = {2: [], 4: []}
for x in range(1, N+1, 2):
    X = path(x, 31)
    for d in range(4, 31):
        V = X[d]
        for g in (2, 4):
            for sg in (g, -g):
                w = 2*(T(V)+sg) - 1
                if w % 3: continue
                y = w//3
                if y % 2 == 0 or not (x < y <= X[1]) or y < 21: continue
                h = H_star(x, y, d)
                res[g][h if isinstance(h, int) else 'met'] += 1
                if isinstance(h, tuple) or h >= 0:
                    best[g].append((h if isinstance(h, int) else 999, x, y, d, y % 9, round(max(X[d-j] for j in range(6))/y, 3)))
for g in (2, 4):
    best[g].sort(reverse=True)
    print('gap', g, ': H* histogram (-1 = fails before alignment):', sorted(res[g].items(), key=lambda kv: str(kv[0])))
    print('   top (H*, x, y, d, y%9, max_{j<=5}/y):', best[g][:8])
