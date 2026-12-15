"""Independent recount of N266 sec. 5: covered dates (closed factor-three band test) on four
3x+1 paths up to the first 1, for delta in {1/4, 1/2, 1, 2}; plus the half-open band of the N266
statement (y < 3 A rho^j + 1/2) and the complexity test with C = 2, 3 for comparison."""
import sys, os, time
sys.path.insert(0, os.path.dirname(__file__))
from common import *

deltas = [0.25, 0.5, 1, 2]
for x in [27, 4395, 63728127, 2**30 - 1]:
    t = time.time()
    y = orbit(x, stop_at={1})
    n = len(y) - 1
    h = heights(y)
    out = []
    for upper in ['closed', 'half']:
        B = Band(y, 3, upper)
        best = B.best_lengths()
        out.append((upper, [sum(best[i] >= dl * h[i] for i in range(n)) for dl in deltas], B.exact, max(best)))
    bits = [v % 2 for v in y[:-1]]
    comp = []
    for C in (2, 3):
        cb = complexity_best(bits, C)
        comp.append((C, [sum(cb[i] >= dl * h[i] for i in range(n)) for dl in deltas], max(cb)))
    print(x, n, out, 'complexity:', comp, '%.1fs' % (time.time() - t), flush=True)
