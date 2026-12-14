"""Numerical sanity check (not a proof) of the two-sided barrier estimate N141 imports from N139:
   Pr( S_j >= -a - C log2(1+min(j,k-j)) for all j <= k,  S_k = u ) = O_C((1+a)(1+a+max(u,0)) / k^{3/2})
for the letter walk S_j = p j - o_j with independent letters (1 w.p. p, 2 w.p. 1-p).
Exact DP over o_j, restricted to a window of +-10 standard deviations (mass outside < 1e-20).
Run: python3 -I indep_barrier.py
"""
import math, time
T0 = time.time()
p = 2 - math.log2(3)
def run(k, a, C):
    sd = math.sqrt(k * p * (1 - p))
    lo = 0; prob = [1.0]            # prob[i] is for o = lo + i
    for j in range(1, k + 1):
        new = [0.0] * (len(prob) + 1)
        for i, q in enumerate(prob):
            if q:
                new[i + 1] += q * p
                new[i] += q * (1 - p)
        bar = -a - C * math.log2(1 + min(j, k - j))
        # barrier: p*j - o >= bar  <=>  o <= p*j - bar
        omax = math.floor(p * j - bar + 1e-12)
        wlo = max(0, math.floor(p * j - 10 * sd)); whi = min(j, omax, math.ceil(p * j + 10 * sd))
        # trim to [wlo, whi]
        s = max(0, wlo - lo); e = whi - lo + 1
        prob = new[s:e] if e > s else [0.0]; lo = lo + s
    worst = 0.0; total = sum(prob)
    for i, q in enumerate(prob):
        u = p * k - (lo + i)
        if q > 0:
            worst = max(worst, q * k ** 1.5 / ((1 + a) * (1 + a + max(u, 0))))
    return worst, total
print('   C      k     a   max_u P*k^1.5/((1+a)(1+a+u+))   P(barrier held)')
for C in (1, 8):
    for a in (0, 20):
        for k in (400, 1600, 6400, 25600):
            w, tot = run(k, a, C)
            print(f'{C:4d} {k:6d} {a:5d}   {w:10.4f}                     {tot:.4f}')
print(f'done in {time.time()-T0:.1f}s')
