"""Independent brute force of W118's four-step reduction on real integer paths.

For each endpoint X and horizon n, build every start whose n-step shortcut path ends at X,
compute best[t] (largest odd count over all paths of length t into X) and the deficit
d_i = best[n-i] - (odd inputs remaining on the actual path from date i).
For every immediate witness s (x_s even, x_s = 1 mod 3, d_s = 1, d_{s+1} = 0, with an odd
input before s and an odd input after s) check:
  * the index j of s in its even string is even and at most one further even follows;
  * when j = 2 the previous odd input u has deficit at most 2;
  * a useful date t in [s-4, s-1] exists with at most one odd input in [t, s) and x_t <= 16 x_s,
    where useful = odd with d in {1,2}, or even with d = 2, or even = 2 mod 3 with d_t=1, d_{t+1}=0;
  * at every useful date, no start that rejoins the actual path after one step attains best.
Failures of the third check are classified (s small, short observation time, other).
"""
import random, sys
from collections import Counter

def T(x):
    return (3*x+1)//2 if x % 2 else x//2

def trees(X, n):
    level = {X: 0}
    best = [0]
    for _ in range(n):
        nxt = {}
        for y, c in level.items():
            nxt[2*y] = c
            if y % 3 == 2:
                nxt[(2*y-1)//3] = c+1
        level = nxt
        best.append(max(level.values()))
    return best, level

def useful(x, d, t):
    if x[t] % 2 and d[t] in (1, 2): return 'odd12'
    if x[t] % 2 == 0 and d[t] == 2: return 'even2'
    if x[t] % 2 == 0 and x[t] % 3 == 2 and d[t] == 1 and d[t+1] == 0: return 'delayed'
    return None

def immediate_alternatives(x, t):
    """starts other than x[t] whose first step lands on x[t+1]"""
    y = x[t+1]
    alts = [2*y]
    if y % 3 == 2: alts.append((2*y-1)//3)
    return [z for z in alts if z != x[t]]

def run(endpoints, n, stats, fails):
    for X in endpoints:
        best, starts = trees(X, n)
        for seed, cnt in starts.items():
            x = [seed]
            for _ in range(n): x.append(T(x[-1]))
            rem = [0]*(n+1)
            for i in range(n-1, -1, -1): rem[i] = rem[i+1] + x[i] % 2
            d = [best[n-i] - rem[i] for i in range(n+1)]
            assert d[n] == 0 and min(d) >= 0
            assert all(abs(d[i+1]-d[i]) <= 1 for i in range(n))
            odd = [i for i in range(n) if x[i] % 2]
            for s in range(n):
                if x[s] % 2 or x[s] % 3 != 1 or d[s] != 1 or d[s+1] != 0: continue
                prev = [i for i in odd if i < s]
                nxt = [i for i in odd if i > s]
                if not prev or not nxt: continue
                u = prev[-1]; j = s-u
                assert j % 2 == 0, (seed, X, s)
                assert nxt[0] - s in (1, 2)
                stats['immediate'] += 1
                if j == 2:
                    assert d[u] <= 2
                    stats['j=2, d_u=%d' % d[u]] += 1
                found = []
                for t in range(max(0, s-4), s):
                    c = useful(x, d, t)
                    if c and sum(v % 2 for v in x[t:s]) <= 1 and x[t] <= 16*x[s]:
                        found.append(c)
                        # definitional check: no one-step rejoin attains the maximum at t
                        for z in immediate_alternatives(x, t):
                            gain = z % 2 - x[t] % 2    # odd count over the single step
                            assert gain < d[t]
                if found:
                    stats['found'] += 1
                    continue
                # classify the failure
                gap = nxt[0]-u
                if j == 2 and s - 3 < 0:
                    why = 'u has no preceding step (s=2)'
                elif j == 2 and d[u] == 0 and gap == 3:
                    yv = x[u+3]; a = u+3
                    while a < n and x[a] % 2: a += 1
                    why = 'length-three tie row beyond horizon' if a+2 > n else 'OTHER'
                elif j == 2 and x[u] % 3 == 0:
                    why = 'u divisible by 3'
                else:
                    why = 'OTHER'
                fails[why] += 1
                if why.startswith('length-three'):
                    # terminal: no later witness date (even input, deficit 1 -> 0) with a later odd input
                    later = [s2 for s2 in range(s+1, n) if x[s2] % 2 == 0 and d[s2] == 1 and d[s2+1] == 0
                             and any(i > s2 for i in odd)]
                    assert not later, (seed, X, s, later)
                    stats['short-time exception is the last witness'] += 1
                if why == 'OTHER':
                    print('UNEXPECTED', seed, X, s, x, d); sys.exit(1)

random.seed(2026)
stats, fails = Counter(), Counter()
run(range(1, 401), 20, stats, fails)
run([random.getrandbits(40) for _ in range(300)], 20, stats, fails)
run([random.getrandbits(64) for _ in range(150)], 22, stats, fails)
print('stats', dict(stats))
print('no useful date found, by reason', dict(fails))
