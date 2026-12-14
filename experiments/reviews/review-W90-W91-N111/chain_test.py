"""Integer-level test of W90's replacement-chain lemma at small scale, for the
Collatz shortcut map (sign=+1) and its 3n-1 mirror (sign=-1).

For a start u, a move is any positive v < u with T^s(v) = T^r(u), 0 <= r, s <= K.
We record h = r - s and e = (#odd among r steps of u) - (#odd among s steps of v)
and test, with eps = K/(3*m) where m is the smallest state on the two paths:
  (1) |log(u/v) - (h log2 - e log3)| <= eps            (product formula)
  (2) h != 0  =>  Delta = h log2 - e log3 > 0, and e <= h p/q (h>0), e <= h a/b (h<0)
  (3) h > 0 => h <= Rk * log(u/v);  h < 0 => |h| <= Lk * log(u/v)
Then we follow chains (choosing the smallest, the largest, or a random smaller v)
to a minimum at depth K and test
  (4) w/x <= (1+1e-9) * bound(j), j = terminal date - 0
  (5) agreement deadline: T^(tau - t)(w) == T^tau(x) at tau = t + ceil(Lk*log(x/w)) + K
  (6) positive-shift sum <= Rk*log(x/w), negative-shift sum <= Lk*log(x/w)
"""
import math, random, sys
from fractions import Fraction as Fr

sign = int(sys.argv[1]) if len(sys.argv) > 1 else 1
K = int(sys.argv[2]) if len(sys.argv) > 2 else 20
TRIALS = int(sys.argv[3]) if len(sys.argv) > 3 else 400
random.seed(12345 + sign)
ln2, ln3 = math.log(2), math.log(3)
alpha = ln2/ln3

def T(x):
    return x//2 if x % 2 == 0 else (3*x + sign)//2

def preimages(y):
    out = [2*y]
    t = 2*y - sign
    if t > 0 and t % 3 == 0 and (t//3) % 2 == 1:
        out.append(t//3)
    return out

def fwd(x, n):
    states = [x]
    for _ in range(n):
        states.append(T(states[-1]))
    return states

def farey(K):
    lo = max(((math.floor(qq*alpha), qq) for qq in range(1, K+1)), key=lambda t: Fr(t[0], t[1]))
    hi = min(((math.floor(bb*alpha)+1, bb) for bb in range(1, K+1)), key=lambda t: Fr(t[0], t[1]))
    return lo, hi
(p, q), (a, b) = farey(K)
assert a*q - p*b == 1 and q + b > K
dp, dm = q*ln2 - p*ln3, a*ln3 - b*ln2
EPS_CAP = K/(3*2**25)            # all tested states stay above 2^25
Rk, Lk = q/(dp - EPS_CAP), b/(dm - EPS_CAP)

def bound(j):
    if j >= 0:
        return 3**((j*p)//q) / 2**j
    return 2**(-j) / 3**(-((j*a)//b))

def moves(u):
    """all (v, r, s) with v < u, T^s(v) = T^r(u)"""
    fu = fwd(u, K)
    res = []
    for r in range(K+1):
        frontier = [fu[r]]
        for s in range(1, K+1):
            nxt = []
            for y in frontier:
                nxt.extend(preimages(y))
            frontier = nxt
            for v in frontier:
                if v < u:
                    res.append((v, r, s))
    return res

def odd_count(x, n):
    return sum(1 for y in fwd(x, n)[:-1] if y % 2)

MAXSTEPS = 60
stats = dict(capped=0, moves=0, zero_shift=0, pos=0, neg=0, chains=0, chain_steps=0, max_chain=0,
             viol1=0, viol2=0, viol3=0, viol4=0, viol5=0, viol6=0, min_state=10**30, max_ratio=0.0)
for trial in range(TRIALS):
    u0 = random.randrange(2**38, 2**40)
    # per-move tests on the start
    for (v, r, s) in moves(u0):
        pu, pv = fwd(u0, r), fwd(v, s)
        mstate = min(min(pu), min(pv)); stats['min_state'] = min(stats['min_state'], mstate)
        h = r - s; e = odd_count(u0, r) - odd_count(v, s)
        eps = K/(3*mstate)
        lam = math.log(u0/v); Delta = h*ln2 - e*ln3
        stats['moves'] += 1
        if abs(lam - Delta) > eps + 1e-12: stats['viol1'] += 1
        if h == 0:
            stats['zero_shift'] += 1
            continue
        if h > 0:
            stats['pos'] += 1
            if not (Delta > 0 and e*q <= h*p): stats['viol2'] += 1
            if h > Rk*lam + 1e-9: stats['viol3'] += 1
        else:
            stats['neg'] += 1
            if not (Delta > 0 and e*b <= h*a): stats['viol2'] += 1
            if -h > Lk*lam + 1e-9: stats['viol3'] += 1
    # chains under three choice rules
    for rule in ('smallest', 'random'):
        x = u0; date = 0; cur = x; possum = negsum = 0; steps = 0
        while True:
            mv = moves(cur)
            if not mv:
                break
            if steps >= MAXSTEPS:
                stats['capped'] += 1
                break
            if rule == 'smallest': v, r, s = min(mv)
            else: v, r, s = random.choice(mv)
            h = r - s
            if h > 0: possum += h
            else: negsum -= h
            date += h; cur = v; steps += 1
        w, t = cur, date   # (when capped, w is the last integer reached; (4)-(6) still apply to the partial chain)
        stats['chains'] += 1; stats['chain_steps'] += steps; stats['max_chain'] = max(stats['max_chain'], steps)
        ratio = (w/x)/bound(t)
        stats['max_ratio'] = max(stats['max_ratio'], ratio)
        if ratio > 1 + 1e-9: stats['viol4'] += 1
        dec = math.log(x/w) if w < x else 0.0
        if possum > Rk*dec + 1e-9 or negsum > Lk*dec + 1e-9: stats['viol6'] += 1
        tau = t + math.ceil(Lk*dec) + K
        if tau - t < 0 or fwd(w, tau - t)[-1] != fwd(x, tau)[-1]: stats['viol5'] += 1
print(f'sign={sign:+d} K={K} p/q={p}/{q} a/b={a}/{b} Rk={Rk:.1f} Lk={Lk:.1f}')
print(stats)
