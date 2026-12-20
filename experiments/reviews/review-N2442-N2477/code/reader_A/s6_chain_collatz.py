"""Audit N2442, sections 2-3 on genuine Collatz trajectories at widths where 400u < b.
For random starts x < 2^b compute u*(x) = least u for which x passes every record test (3)
('good' for u  <=>  u*(x) <= u), then follow section 2 with u = max(1,u*) (the tightest
admissible u) and with 2u, asserting every pointwise claim of sections 2 and 3:
  record chain, gain > .12R, 0 <= R' <= .88R, time < 9b, (4), x_tau < (1+4b)2^{400u},
  x_i < (1+4b) 2^{b-di+L} for all i<=tau, and the sharper x_i < (1+i/3) 2^{b-h_i}.
Also records how the bound would look if only H_j <= 2^{dj+L} (not h_j <= b) were used."""
import sys, os, math, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # audit dir holds only my own scripts
from chainlib import ALPHA, D, records_and_ustar, chain_check

def trajectory(x, steps):
    q = np.zeros(steps+1, dtype=np.int64)
    lx = np.zeros(steps+1, dtype=np.float64)
    v, qq = x, 0
    for i in range(steps+1):
        q[i] = qq
        lx[i] = math.log2(v)
        if v & 1:
            qq += 1; v = (3*v+1) >> 1
        else:
            v >>= 1
    return q, lx

rng = random.Random(24420)
print("columns: b | u*(x) | u used | blocks tau/b R_tau | min gain/R  max R'/R | max|h-di|/sqrt(bu) | "
      "max_i log2 x_i-(log2(1+4b)+b-di+L) (<0) | sharp slack log2 x_i - log2((1+i/3)2^{b-h_i}) (<0) | "
      "worst (b - d i - L) over i<=tau")
tot = 0
ustars = {}
for b, nsamp in ((3000, 12), (10000, 8), (30000, 4)):
    for s in range(nsamp):
        x = rng.randrange(1, 1 << b)
        q, lx = trajectory(x, 13*b + 1)
        h, rec, cand, ustar = records_and_ustar(q, b)
        ustars.setdefault(b, []).append(ustar)
        for mult in (1.0, 2.0):
            u = max(1.0, ustar)*mult
            if u > b: continue
            st = chain_check(q, h, rec, b, u, logx=lx)
            tau = st['tau']
            L = 26*math.sqrt(b*u)
            # the route via H_j <= 2^{dj+L} only: bound 2^{b-di+L} + (i/3) 2^{2L}; compare to the claim
            idx = np.arange(tau+1)
            worst_room = float((b - D*idx - L).min())      # < 0 means 2^{2L} term would dominate
            tot += 1
            print("%6d | %7.3f | %7.3f | %2d %6.3f %8.1f | %.4f %.4f | %7.3f | %10.1f | %8.3f | %9.1f"
                  % (b, ustar, u, st['blocks'], st['tau_over_b'], st['R_tau'], st['min_gain_ratio'] if st['blocks'] else float('nan'),
                     st['max_shrink'], st['maxdev_over_sqrt_bu'], st['max_slack_x'], st['max_slack_x_sharp'], worst_room))
for b, v in ustars.items():
    print("b=%d: u*(x) over %d random starts: min %.2f median %.2f max %.2f  (0.5*ln b = %.2f)"
          % (b, len(v), min(v), sorted(v)[len(v)//2], max(v), 0.5*math.log(b)))
print("SUMMARY: %d (start,u) cases, every assertion of sections 2-3 held" % tot)
