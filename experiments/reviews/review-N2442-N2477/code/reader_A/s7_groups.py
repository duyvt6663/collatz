"""Audit N2442, section 3 kernels and plausibility of the centering m_i = min(d i, b).
(K1) for every start and date i with max_{j<=i} H_j <= Y:   x_i < (1+i/3) Y/H_i        (exact)
(K2) for every date i, pair (k,y) and threshold M: #{x: (q_i,x_i)=(k,y), max_{j<i}H_j<=M} <= 1+(i/3)M
     (checked at every M equal to a member's own max, which is where the count jumps)   (exact)
(K3) joint groups move together: the group of (k,z) at date i lies inside one group at date i+1.
Then: distribution over starts of log2 J_i and log2 N_i against m_i, entropies against (b-di)_+,
and the width-18 numbers quoted in section 5."""
import sys, math
from collections import Counter, defaultdict
from fractions import Fraction

ALPHA = math.log2(3); D = 1 - ALPHA/2

def kernels(b):
    Y = 1 << b
    IMAX = int(b/0.12) + 1
    pow3 = [3**k for k in range(IMAX+2)]
    groups = defaultdict(list)        # (i,k,y) -> list of (maxH_before_i as Fraction, x)
    k1_worst = -1e9
    dates = sorted(set([1, 2, 3, b//2, b, 2*b, 3*b, 4*b, int(4.8*b), 6*b, IMAX]))
    for x in range(1, Y):
        v, q = x, 0
        mi, mq = 0, 0                 # argmax of H_j over j<=i  (date, count)
        pmi, pmq = None, None         # argmax over j<i
        for i in range(IMAX+1):
            # update running max with date i
            if i > 0:
                pmi, pmq = mi, mq
                if (pow3[mq] << (i-mi)) > pow3[q]:      # H_i > H_mi  <=> 2^(i-mi) 3^mq > 3^q
                    mi, mq = i, q
            # K1: if max_{j<=i} H_j <= Y then x_i * H_i < (1+i/3) Y  <=> 3 v 2^i < (3+i) 2^b 3^q
            if (1 << mi) <= (pow3[mq] << b):
                assert 3*v*(1 << i) < (3+i)*(pow3[q] << b), ("K1 fails", b, x, i)
                lhs = math.log2(v) + i - ALPHA*q - b - math.log2(1+i/3)
                k1_worst = max(k1_worst, lhs)
            if i in dates and i > 0:
                groups[(i, q, v)].append((Fraction(1 << pmi, pow3[pmq]), x))
            if v & 1:
                q += 1; v = (3*v+1) >> 1
            else:
                v >>= 1
    # K2
    worst = 0.0; ngroups = 0
    for (i, k, y), mem in groups.items():
        ngroups += 1
        mem.sort()
        H = Fraction(1 << i, pow3[k])
        for r, (M, x) in enumerate(mem, start=1):
            # all members up to rank r have max_{j<i} H_j <= M
            assert r <= 1 + Fraction(i, 3)*M, ("K2 fails", b, i, k, y, r, M)
            assert H*y - Fraction(k, 3)*M <= x <= H*y
            worst = max(worst, r/float(1 + Fraction(i, 3)*M))
    print("b=%d: K1 holds for all starts and all dates i<=%d (max log2 slack %.3f < 0); "
          "K2 holds for %d joint groups at dates %s (max count/(1+iM/3) = %.3f)"
          % (b, IMAX, k1_worst, ngroups, dates, worst))

def replay(b, show):
    total = (1 << b) - 1
    joint = Counter({(0, x): 1 for x in range(1, total+1)})
    tmax = max(show)
    rows = []
    for t in range(tmax+1):
        if t:
            step = Counter()
            for (k, z), m in joint.items():
                step[(k + (z & 1), (3*z+1) >> 1 if z & 1 else z >> 1)] += m
            for (k, z), m in joint.items():          # K3
                assert step[(k + (z & 1), (3*z+1) >> 1 if z & 1 else z >> 1)] >= m
            joint = step
        if t in show:
            vals = Counter()
            for (k, z), m in joint.items(): vals[z] += m
            assert sum(vals.values()) == total
            m_i = min(D*t, b)
            def wq(counter, p):      # weighted quantile over STARTS of log2(group size)
                items = sorted(counter.values()); acc = 0
                for m in items:
                    acc += m
                    if acc >= p*total: return math.log2(m)
            def ent(counter):
                return math.log2(total) - math.fsum(m*math.log2(m) for m in counter.values())/total
            rows.append((t, m_i, wq(joint, .05), wq(joint, .5), wq(joint, .95), wq(vals, .05), wq(vals, .5), wq(vals, .95),
                         max(b - D*t, 0), ent(vals), ent(joint), max(vals.values()), max(joint.values()), len(vals), len(joint)))
    print("b=%d  (log2 group size of a uniformly sampled start: 5%% / median / 95%% quantiles)" % b)
    print("   date    m_i | log2 J: q05   med   q95 | log2 N: q05   med   q95 | (b-di)+  H(x_i) H(q_i,x_i) |   max N    max J | #values #pairs")
    for r in rows:
        print("  %5d %6.2f | %10.2f %5.2f %5.2f | %10.2f %5.2f %5.2f | %7.2f %7.2f %9.2f | %7d %7d | %6d %6d" % r)

if __name__ == "__main__":
    for b in (8, 10, 12):
        kernels(b)
    for b in (14, 18):
        c = 1/D
        show = sorted(set([0, b, 2*b, 3*b, 4*b, math.ceil(c*b), 6*b, (176*b+24)//25, 9*b]))
        replay(b, show)
