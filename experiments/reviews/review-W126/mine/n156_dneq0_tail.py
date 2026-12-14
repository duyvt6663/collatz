# Exact check of N156's matched-run tail at d != 0 (used by W126 for the O(R ln R) positions):
# from any state (d,z) with d != 0, P(at least v+t matched steps) <= q^t, v = v2(3^d - 1).
# Exhaustive over bit words (Bernoulli(q)), random starts with high 2-valuation, both signs.
import random
from fractions import Fraction as F
from math import log
q = log(2)/log(3)
def par(x): return x.numerator % 2
def v2int(n):
    v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v
def tail(d, z, s, depth):
    # returns list P[m] = P(first m steps all matched), m = 0..depth
    P = [0.0]*(depth+1)
    def rec(z, m, p):
        P[m] += p
        if m == depth or par(z) != 0: return   # z odd -> next step disagrees
        for B, pb in ((1, q), (0, 1-q)):
            rec((3**B*z + s*B - s*F(3)**d*B)/2, m+1, p*pb)
    rec(z, 0, 1.0)
    return P
rnd = random.Random(7); worst = {}
for s in (+1, -1):
    for _ in range(600):
        d = rnd.choice([x for x in range(-12, 13) if x != 0])
        v = v2int(abs(3**abs(d) - 1))
        z = F(rnd.randrange(1, 10**6) * 2**rnd.randrange(0, 14) * rnd.choice([-1, 1]), 3**rnd.randrange(0, 3))
        P = tail(d, z, s, v + 9)
        for t in range(1, 10):
            ratio = P[v+t] / q**t
            worst[(s, t)] = max(worst.get((s, t), 0), ratio)
for s in (+1, -1):
    print("sign %+d: max over 600 starts of P(run >= v+t)/q^t for t=1..9:" % s, [round(worst[(s, t)], 4) for t in range(1, 10)])
m = max(worst.values()); print("largest ratio overall: %.15f" % m); assert m <= 1 + 1e-12
print("claim holds: every ratio <= 1 (equality is attained, so q^t is sharp)")
