"""Audit N2442, section 2.  The claims of section 2 use only the odd-count sequence (q_i)
and the record tests (3); they do not use the Collatz map.  So they can be attacked with
ARBITRARY 0/1 sequences built by greedy adversaries that stay just inside every test (3)
at every record (i <= 12b, H_i <= Y), at realistic sizes where 400u < b."""
import sys, os, math, heapq, random
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # audit dir holds only my own scripts
from chainlib import ALPHA, D, records_and_ustar, chain_check

def build(b, u, policy, seed=0):
    rng = random.Random(seed)
    N = 13*b + 2
    q = np.zeros(N, dtype=np.int64)
    up, lo = [], []                    # heaps of (limit, expiry)
    G2, qq, hmax = 0, 0, 0.0
    # record at date 0
    def push(j, G2, h):
        R = b - h
        n = int(math.floor(R))
        if n >= 1:
            W = 2*math.sqrt(u*R)
            heapq.heappush(up, (G2 + W, j + n)); heapq.heappush(lo, (-(G2 - W), j + n))
    push(0, 0, 0.0)
    for j in range(N-1):
        t = j + 1
        while up and up[0][1] < t: heapq.heappop(up)
        while lo and lo[0][1] < t: heapq.heappop(lo)
        U = up[0][0] if up else float('inf')
        Lw = -lo[0][0] if lo else -float('inf')
        # NOTE: lazy deletion only at the top; a stale entry below the top is never binding
        # before the top is, so U (min) may only be too small if the top is live -- fine.
        pref = policy(j, G2, U, Lw, rng)
        order = (pref, -pref)
        for s in order:
            if Lw <= G2 + s <= U:
                break
        else:
            return None, j             # dead end: no feasible continuation
        G2 += s
        if s == 1: qq += 1
        q[t] = qq
        h = t - ALPHA*qq
        if h >= hmax:
            hmax = h
            if t <= 12*b and h <= b:
                push(t, G2, h)
    return q, None

POL = {
    'max-odd  (slowest climb)': lambda j, G, U, L, r: 1,
    'max-even (fastest climb)': lambda j, G, U, L, r: -1,
    'zigzag period 200':        lambda j, G, U, L, r: 1 if (j // 200) % 2 == 0 else -1,
    'zigzag period 3000':       lambda j, G, U, L, r: 1 if (j // 3000) % 2 == 0 else -1,
    'random p=0.5':             lambda j, G, U, L, r: 1 if r.random() < 0.5 else -1,
    'random p=0.7 odd':         lambda j, G, U, L, r: 1 if r.random() < 0.7 else -1,
    'random p=0.3 odd':         lambda j, G, U, L, r: 1 if r.random() < 0.3 else -1,
}

cases = [(2000, 1.0), (2000, 4.9), (6000, 1.0), (6000, 3.0), (20000, 1.0), (20000, 10.0),
         (60000, 1.0), (60000, 38.0)]
if len(sys.argv) > 1:
    cases = [(int(sys.argv[1]), float(sys.argv[2]))]
print("columns: b u policy | ustar(<=u means good) blocks tau/b inspected/b(<9) min gain/R(>.12) max R'/R(<=.88) max|h_i-di|/sqrt(bu)(<25.6)")
agg = dict(min_gain=9, max_shrink=0, max_dev=0, max_insp=0, n=0, dead=0)
for b, u in cases:
    for name, pol in POL.items():
        q, dead = build(b, u, pol, seed=b + int(10*u))
        if q is None:
            agg['dead'] += 1
            print("%6d %5.1f %-26s dead end at date %d (sequence cannot be continued inside the tests)" % (b, u, name, dead))
            continue
        h, rec, cand, ustar = records_and_ustar(q, b)
        assert ustar <= u*(1+1e-12), ("generator produced a non-good sequence", ustar)
        st = chain_check(q, h, rec, b, u)
        agg['n'] += 1
        agg['min_gain'] = min(agg['min_gain'], st['min_gain_ratio'])
        agg['max_shrink'] = max(agg['max_shrink'], st['max_shrink'])
        agg['max_dev'] = max(agg['max_dev'], st['maxdev_over_sqrt_bu'])
        agg['max_insp'] = max(agg['max_insp'], st['inspected_over_b'])
        print("%6d %5.1f %-26s | %8.4f %3d %7.4f %7.4f %8.4f %8.4f %8.4f"
              % (b, u, name, ustar, st['blocks'], st['tau_over_b'], st['inspected_over_b'],
                 st['min_gain_ratio'], st['max_shrink'], st['maxdev_over_sqrt_bu']))
print("SUMMARY: %d good adversarial sequences, %d dead ends; all section-2 assertions passed; "
      "worst min gain/R = %.5f (>0.12), worst R'/R = %.5f (<=0.88), worst inspected/b = %.4f (<9), "
      "worst max|h_i-di|/sqrt(bu) = %.4f (<25.598<26)"
      % (agg['n'], agg['dead'], agg['min_gain'], agg['max_shrink'], agg['max_insp'], agg['max_dev']))
