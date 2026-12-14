#!/usr/bin/env python3
"""End trimming in W124's collision lemma. Paths x_0..x_N are distinct but their continuation enters a cycle
(Collatz: the path ends at 1; mirror: it ends on the 5-7-10 or 17-cycle). Then two rivals with one T^L image can meet
the path at different aligned dates. W124 claims: if both meeting dates are <= N-R and |t1-t2| <= R then t1 = t2."""
import sys
from collections import defaultdict
sys.path.insert(0, '.')
from indep_checks_lib import T, preds, fwd, path, rival_layers, A

def run(sign, seeds, L=3, hmax=4, Dmax=3):
    viol_untrimmed = 0; viol = defaultdict(int); groups = 0; multi_t = 0
    for w in seeds:
        xs = [w]
        while True:
            nx = T(xs[-1], sign)
            if nx in xs: break
            xs.append(nx)
        xs = xs[-26:]            # keep the last 26 distinct states before the cycle (bounded tree depth)
        if tuple(xs) in seen: continue
        seen.add(tuple(xs))
        N = len(xs) - 1
        if N < 12: continue
        recs = defaultdict(list)    # z -> [(t, e)]
        for e in range(1, N+1):
            lay = rival_layers(xs, e, sign, e + hmax)
            oddA = {A(xs, i, e): i for i in range(e) if xs[i] & 1}
            for d, layer in lay.items():
                if d <= L: continue
                for y, a in layer.items():
                    use = (a in oddA and d - (e - oddA[a]) <= hmax) or (d <= e and A(xs, e-d, e) - a <= Dmax)
                    if use:
                        recs[fwd(y, L, sign)[0]].append((e-d, e))
        for z, lst in recs.items():
            groups += 1
            if len({t for t, e in lst}) > 1: multi_t += 1
            for (t1, e1) in lst:
                for (t2, e2) in lst:
                    if t1 < t2:
                        for R in range(t2 - t1, N - max(e1, e2) + 1):
                            viol[R] += 1
    return groups, multi_t, {R: viol[R] for R in sorted(viol)}

seen = set()
for sign, seeds in ((+1, range(3, 20000)), (-1, range(3, 20000))):
    g, m, v = run(sign, seeds)
    print('sign', sign, 'image groups', g, 'groups with >1 aligned date', m)
    print('   violations of "|t1-t2|<=R => t1=t2" when both e<=N-R, by R (only R with any):', v)
