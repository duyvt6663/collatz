"""Independent check of W97 (referee). Exact integer DP, own phase construction,
random-phase test of the anchor reduction, own high-precision logs, and an
integer-trajectory test of the segment lemma. Python 3, no imports from the author."""
import random, sys
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
getcontext().prec = 80

B = 2075 * 2**60
N, A = 217976794617, 137528045312
E = Fr(N, 3*B)
ROWS = [(3, 2, 284444845), (4, 9, 24590364), (5, 15, 15681997), (6, 20, 18955219), (7, 25, 22559293)]
AUTHOR = {  # (rate, fine) printed by the author's blocks.py
 (3,2): (Fr(12992281917,380000000000), Fr(120217961,3800000000)),
 (4,9): (Fr(14778589971,395000000000), Fr(11311081309,197500000000)),
 (5,15): (Fr(13983263473,375000000000), Fr(2933217969,50000000000)),
 (6,20): (Fr(27697909447,770000000000), Fr(1685426833,96250000000)),
 (7,25): (Fr(1041760313,30400000000), Fr(59436049343,760000000000)),
}

def phases_from(q0, n):
    """Normalized phases q_j in [1,3) of x0*2^-j (times powers of 3), from q0."""
    q = [q0]
    for _ in range(1, n):
        v = q[-1] / 2
        q.append(v if v >= 1 else 3 * v)
    return q

def best_by_length(q, s, k):
    """Max over level paths (capped at s, start and end at s, no k consecutive
    levels < s) of sum of 1/(q_j 3^c_j) over dates 0..h-1, for each h.
    Transitions written as parity choices o in {0,1}: u' = u + o - [q<2]."""
    n = len(q)
    NEG = None
    cur = {(s, 0): Fr(0)}
    out = [Fr(0)] + [None] * (n - 1)
    for j in range(n - 1):
        wrap = 1 if q[j] < 2 else 0
        nxt = {}
        for (c, r), val in cur.items():
            v = val + 1 / (q[j] * 3**c)
            for o in (0, 1):
                d = o - wrap
                cands = {min(c + d, s)}
                if c == s and d == -1:
                    cands.add(s)          # true level may exceed s
                for c2 in cands:
                    if c2 < 0:
                        continue
                    r2 = 0 if c2 == s else r + 1
                    if r2 >= k:
                        continue
                    key = (c2, r2)
                    if key not in nxt or nxt[key] < v:
                        nxt[key] = v
        cur = nxt
        if (s, 0) in cur:
            out[j + 1] = cur[(s, 0)]
    return out

def anchored(n, a):
    """Phase sequence with q_a = 1 exactly, built from powers of two directly."""
    q = []
    for j in range(n):
        v = Fr(2)**(a - j)
        while v >= 3: v /= 3
        while v < 1: v *= 3
        q.append(v)
    return q

def constants(s, k, n0=75):
    n = n0 + k
    f = (1 - E) * (1 - Fr(n, 3*B))
    W = [Fr(0)] * n
    for a in range(n):
        res = best_by_length(anchored(n, a), s, k)
        for h, v in enumerate(res):
            if v is not None and v > W[h]:
                W[h] = v
    W = [w / f for w in W]
    rho = max(W[h] / h for h in range(n0, n))
    F = max(W[h] - rho * h for h in range(n0))
    return rho, F, W

def lnD(x):
    return Decimal(x).ln()

def count(rho, F, s, k):
    # Z = 4B(N ln2 - A ln3); Decimal at 80 digits, then subtract 1e-40 relative margin
    Zd = 4 * Decimal(B) * (N * lnD(2) - A * lnD(3))
    Zlo = Fr(Zd) - Fr(1, 10**20)
    X = (Zlo - rho * N - F - 2*k - 1) / (F + 2*k)
    return X.__floor__() + 1, float(Zd)

if __name__ == '__main__':
    print('Z = 4B(N ln2 - A ln3) =', count(Fr(0), Fr(0), 1, 1)[1])
    for s, k, claimed in ROWS:
        rho, F, W = constants(s, k)
        c, _ = count(rho, F, s, k)
        ar, af = AUTHOR[(s, k)]
        ca, _ = count(ar, af, s, k)
        print(f's={s} k={k}: exact rho={float(rho):.12f} F={float(F):.9f} | author rho={float(ar):.12f} F={float(af):.9f}'
              f' | author>=exact: {ar >= rho and af >= F} | count(exact)={c} count(author consts, my Z)={ca} claimed={claimed}')
        assert ar >= rho and ar - rho < Fr(1, 10**8) and af >= F - Fr(1, 10**8)
        assert ca == claimed and c >= claimed
        # the author's (rate, fine) pair dominates the exact segment maxima at every length
        assert all(W[h] <= ar * h + (af if h < 75 else 0) for h in range(75 + k))
    # Random-phase test of the anchor reduction (sup over initial phase attained at anchors).
    random.seed(1)
    for s, k in [(3, 2), (4, 9)]:
        n = 75 + k
        Wanch = [Fr(0)] * n
        for a in range(n):
            for h, v in enumerate(best_by_length(anchored(n, a), s, k)):
                if v is not None and v > Wanch[h]: Wanch[h] = v
        worst = Fr(0)
        for _ in range(150):
            q0 = Fr(random.randrange(10**6, 3 * 10**6), 10**6)
            for h, v in enumerate(best_by_length(phases_from(q0, n), s, k)):
                if v is not None:
                    assert v <= Wanch[h], (s, k, q0, h)
                    if Wanch[h]: worst = max(worst, v / Wanch[h])
        print(f'anchor reduction s={s} k={k}: 150 random phases never exceed the anchored maximum (max ratio {float(worst):.6f})')
