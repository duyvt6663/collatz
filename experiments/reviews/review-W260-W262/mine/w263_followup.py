"""Full finite N331 local-record conditions on the longest forward survivors found by w263_check.py.
Up to the date before X first drops below y: X_k >= y and no u<y reaches X_k in fewer than k steps;
no u<y reaches U_s in fewer than s+d steps. BFS depth capped at DEPTH (pruning multiples of 3 above y,
whose ancestors are only doublings). 'pass' means no violation found within the cap."""
from common import T, path
from w263_check import exact_first

DEPTH = 34
for (x, y, d) in [(47, 63, 6), (1055, 1527, 28), (1583, 2007, 6), (19055, 27135, 9),
                  (13503, 14419, 11), (9371, 10011, 11)]:
    X = path(x, d+400); U = path(y, 400)
    g = X[d+1]-U[1]
    drop = next(k for k in range(1, len(X)) if X[k] < y)
    H = drop - d - 1
    vx = next((('shortcut into X_k', k, f) for k in range(1, drop)
               for f in [exact_first(X[k], y, min(k-1, DEPTH))] if f is not None), None)
    vu = next((('shortcut into U_s', s, f, 'needs >=', s+d) for s in range(0, H+1)
               for f in [exact_first(U[s], y, min(s+d-1, DEPTH))] if f is not None), None)
    print((x, y, d), 'gap %d; X stays >= y through date d+%d; y%%3=%d; X-check: %s; U-check: %s'
          % (g, H, y % 3, vx or 'pass', vu or 'pass'))
