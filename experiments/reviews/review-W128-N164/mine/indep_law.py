# Independent computation of the W128 limiting gain law at short horizons.
# Method differs from the author's on purpose:
#  - present residue mod 3^t: stationary law of the forward chain x -> x/2 (prob r), (3x+s)/2 (prob q)
#    on Z/3^t, by power iteration in float64 (error <= P(fewer than t ones in ITER steps), printed);
#  - best inverse odd count: explicit integer inverse search from an integer representative (no residue recurrence);
#  - futures: loop over all 2^t actual words, vectorised over residues.
# s = +1 is 3n+1, s = -1 is the 3n-1 mirror.  p = probability of an odd step (q for the W128 model).
import numpy as np, math, sys, time
from math import comb
q = math.log(2)/math.log(3)

def stationary(t, p, s, iters=200):
    m = 3**t; inv2 = (m+1)//2
    x = np.arange(m, dtype=np.int64)
    ev = (x*inv2) % m
    od = ((3*x + s) % m * inv2) % m
    pi = np.full(m, 1.0/m)
    for _ in range(iters):
        pi = np.bincount(ev, weights=pi*(1-p), minlength=m) + np.bincount(od, weights=pi*p, minlength=m)
    err = sum(comb(iters,k)*p**k*(1-p)**(iters-k) for k in range(t))
    return pi, err

def best_counts(t, s, first=None):
    # max odd count over legal inverse words of length t from integer Y = y + 3^t, y in [0, 3^t)
    # first: None (any), 'odd' (first inverse step must be odd), 'even' (must be even)
    m = 3**t
    root = np.arange(m, dtype=np.int64); val = root + m; ones = np.zeros(m, dtype=np.int64)
    for lev in range(t):
        okodd = (2*val - s) % 3 == 0
        if lev == 0 and first == 'odd':
            keep_even = np.zeros_like(okodd)
        else:
            keep_even = np.ones_like(okodd)
        if lev == 0 and first == 'even':
            okodd = np.zeros_like(okodd)
        nv = np.concatenate([2*val[keep_even], (2*val[okodd] - s)//3])
        no = np.concatenate([ones[keep_even], ones[okodd] + 1])
        nr = np.concatenate([root[keep_even], root[okodd]])
        val, ones, root = nv, no, nr
        assert (val > 0).all()
    best = np.full(m, -10**9, dtype=np.int64)
    np.maximum.at(best, root, ones)
    return best

def law(t, p, s):
    m = 3**t; inv2 = (m+1)//2
    pi, err = stationary(t, p, s)
    best = best_counts(t, s)
    bo = best_counts(t, s, 'odd'); be = best_counts(t, s, 'even')
    tail = np.zeros(max(t+2, 6)); first_nonneg = 0.0
    x0 = np.arange(m, dtype=np.int64)
    for w in range(2**t):
        bits = [(w >> j) & 1 for j in range(t)]
        a = sum(bits); pw = p**a * (1-p)**(t-a)
        x = x0.copy()
        for b in bits:
            x = ((3*x + s) % m * inv2) % m if b else (x*inv2) % m
        g = best[x] - a
        assert (g >= 0).all()
        for k in range(1, t+2):
            tail[k] += pw * pi[g >= k].sum()
        # first meeting at exactly t with gain >= 0: rival's last forward bit differs from actual last bit
        fb = bo if bits[-1] == 0 else be
        first_nonneg += pw * pi[fb - a >= 0].sum()
    return tail, first_nonneg, err

if __name__ == '__main__':
    ts = [int(v) for v in sys.argv[1].split(',')] if len(sys.argv) > 1 else [1,3,6,9,10]
    for p, pname in ((q, 'q'), (0.5, '1/2')):
        for s in (1, -1):
            for t in ts:
                t0 = time.time()
                tail, fm, err = law(t, p, s)
                print(f"p={pname} sign={'+' if s>0 else '-'} t={t:2d} gain>=1..4 % = " +
                      ' '.join(f'{100*tail[k]:.6f}' for k in range(1,5)) +
                      f"  P(first meet at exactly t, gain>=0) = {fm:.6f}  stat.err<={err:.1e}  ({time.time()-t0:.1f}s)")
