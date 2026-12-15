"""Independent check of N246 section 2 (partner choice) on real trip-gap-trip pieces.
Exact arithmetic.  A trip at level L: launch y_a<=L with y_{a+1}>L, ends at the first
return y_c<=L (c>a); peak ratio >= rho.  Trips are disjoint and chronological.
For each batch of B trips: v = return of trip 1, candidate partners w = launch of
trip m for m in the last half.  Checks:
  (a) Q_m = E/G = w/G - v exceeds k_m/6 (k_m = intervening launches)   [3n+1]
  (b) Q increases by more than 1/6 between successive candidates        [3n+1]
  (c) #candidates with |R-2^d| < B/100 is at most 6(2B/100+2)+1, so a partner exists
  (d) for the chosen partner: case split, |E_j-E_i| vs B/400 and vs E_i/4-1/4
Mirror (3n-1): same with E' = -E, Q' = -E/G, R' = (|E|+1)/G.
"""
from fractions import Fraction as F
import random, math

def step(y, s): return (3*y+s)//2 if y % 2 else y//2

def v2(n):
    d = 0
    while n % 2 == 0: n //= 2; d += 1
    return d

def trips(p, L, rho):
    out, a = [], 0
    while a < len(p)-1:
        if p[a] <= L < p[a+1]:
            c, pk = a+1, p[a+1]
            while c < len(p) and p[c] > L:
                pk = max(pk, p[c]); c += 1
            if c == len(p): break
            if pk >= rho*L: out.append((a, c))
            a = c
        else:
            a += 1
    return out

def win(p, i, j):
    b = sum(t % 2 for t in p[i:j]); g = F(3**b, 2**(j-i))
    return b, g, p[j]-g*p[i]

def run(sign, p, B, rho):
    # choose the level with most trips among the path's own values (sampled)
    cand = sorted(set(p[::7]))
    best = max(cand[::max(1, len(cand)//400)], key=lambda L: len(trips(p, L, rho)))
    T = trips(p, best, rho)
    stats = dict(level_bits=best.bit_length(), trips=len(T), batches=0, minQexcess=None,
                 mininc=None, maxforbid=0, bound=6*(2*B/100+2)+1, cases={'00':0,'10':0,'11':0},
                 min_ratio_diff_B400=None, fail_d=0)
    for k0 in range(0, len(T)-B+1, B):
        bt = T[k0:k0+B]
        v_idx = bt[0][1]; v = p[v_idx]; d = v2(v)
        prevQ, forb, chosen = None, 0, None
        for m in range(B//2, B):
            w_idx = bt[m][0]
            b, G, E = win(p, v_idx, w_idx)
            Ep = sign*E; Q = Ep/G; R = (Ep+1)/G
            k = m-1
            if sign == 1:
                ex = Q - F(k, 6)
                stats['minQexcess'] = ex if stats['minQexcess'] is None else min(stats['minQexcess'], ex)
            if prevQ is not None:
                inc = Q-prevQ
                stats['mininc'] = inc if stats['mininc'] is None else min(stats['mininc'], inc)
            prevQ = Q
            if abs(R-2**d) < F(B, 100): forb += 1
            elif chosen is None: chosen = (w_idx, G, Ep)
        stats['maxforbid'] = max(stats['maxforbid'], forb)
        stats['batches'] += 1
        if chosen is None: stats['fail_d'] += 1; continue
        w_idx, G, Ep = chosen
        r = 0
        while (p[v_idx+r] % 2, p[w_idx+r] % 2) == (0, 1): r += 1
        key = f"{p[v_idx+r]%2}{p[w_idx+r]%2}"
        stats['cases'][key] += 1
        i = r-(key == '10'); j = r+1
        bi, Si, Ei = win(p, v_idx+i, w_idx+i); bj, Sj, Ej = win(p, v_idx+j, w_idx+j)
        assert bi == bj and Si == Sj
        diff = abs(Ej-Ei)
        q = diff/F(B, 400)
        stats['min_ratio_diff_B400'] = q if stats['min_ratio_diff_B400'] is None else min(stats['min_ratio_diff_B400'], q)
    for kk in ('minQexcess', 'mininc', 'min_ratio_diff_B400'):
        if stats[kk] is not None: stats[kk] = float(stats[kk])
    return stats

def run_levels(sign, p, B, rho, nlev=300):
    vals = sorted(set(p))
    levels = vals[::max(1, len(vals)//nlev)]
    agg = dict(levels=0, trips_max=0, batches=0, minQexcess=None, mininc=None, maxforbid=0,
               cases={'00':0,'10':0,'11':0}, min_ratio_diff_B400=None, fail_d=0)
    global trips
    for L in levels:
        T = trips(p, L, rho)
        agg['trips_max'] = max(agg['trips_max'], len(T))
        if len(T) < B: continue
        agg['levels'] += 1
        orig = trips
        s = run_one(sign, p, B, T)
        agg['batches'] += s['batches']; agg['fail_d'] += s['fail_d']
        agg['maxforbid'] = max(agg['maxforbid'], s['maxforbid'])
        for k in s['cases']: agg['cases'][k] += s['cases'][k]
        for kk in ('minQexcess', 'mininc', 'min_ratio_diff_B400'):
            if s[kk] is not None:
                agg[kk] = s[kk] if agg[kk] is None else min(agg[kk], s[kk])
    agg['bound'] = 6*(2*B/100+2)+1
    return agg

def run_one(sign, p, B, T):
    global trips
    saved = trips
    trips = lambda p_, L_, r_: T
    try:
        return run(sign, p, B, 1)
    finally:
        trips = saved

random.seed(2461)
for sign, name in ((1, '3n+1'), (-1, '3n-1')):
    for bits, steps, B in ((3000, 4000, 6), (3000, 4000, 8), (3000, 4000, 12)):
        y = random.getrandbits(bits) | (1 << (bits-1))
        p = [y]
        for _ in range(steps): p.append(step(p[-1], sign))
        print(name, 'B', B, run_levels(sign, p, B, 1))
