"""Remark check: for coprime p > q >= 2, ||eta (p/q)^i|| < 1/p for all i  <->  integers with q Z' = p Z + (p-q) b, b in {0,1}.
For 3/2 every residue is legal (so the radius-1/3 set is nonempty: AFS 2008 / Bugeaud Thm 3.16); for 9/8 only Z = 0,7 mod 8."""
from fractions import Fraction as Q
import math, random
random.seed(7)
def dist(x):
    f = x - math.floor(x); return min(f, 1 - f)
for p, q in ((3, 2), (9, 8), (5, 4), (7, 4), (7, 5)):
    legal = [z for z in range(q) if any((p*z + (p-q)*b) % q == 0 for b in (0, 1))]
    fails = 0; runs = 0
    for _ in range(300):
        # real -> integer on random eta, then integer -> real reconstruction on the same steps
        eta = Q(random.randrange(1, 10**9), random.randrange(1, 10**6)); v = eta; Z = [math.floor(q*v)]; bits = []
        while dist(v) < Q(1, p) and len(bits) < 40:
            b = 1 if v - math.floor(v + Q(1, 2)) < 0 else 0
            Zn = math.floor(p*v)
            if q*Zn != p*Z[-1] + (p-q)*b: fails += 1
            bits.append(b); Z.append(Zn); v *= Q(p, q)
        runs += len(bits)
    # integer -> real: random legal paths, tail y_n = 1/2 * (p-q)/(p-q) ... use y = (1/p) sum (p-q) b (q/p)^j
    for _ in range(300):
        z = random.randrange(1, 10**6); path = [z]; bits = []
        for _ in range(20):
            bs = [b for b in (0, 1) if (p*path[-1] + (p-q)*b) % q == 0]
            if not bs: break
            b = random.choice(bs); bits.append(b); path.append((p*path[-1] + (p-q)*b)//q)
        n = len(bits); y = Q(1, 2)
        ys = [None]*(n+1); ys[n] = y
        for i in range(n-1, -1, -1): ys[i] = ((p-q)*bits[i] + q*ys[i+1]) / p
        eta = (path[0] + ys[0]) / q; v = eta
        for i in range(n):
            if not (q*v == path[i] + ys[i] and dist(v) < Q(1, p)): fails += 1
            v *= Q(p, q)
    print('p/q = %d/%d: legal residues mod q = %s ; real->int steps %d ; failures %d' % (p, q, legal, runs, fails))
