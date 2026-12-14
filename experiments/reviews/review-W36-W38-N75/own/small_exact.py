"""Independent exact checks of W36 at small levels (own code; imports the author's
record.py only to compare against it).
1. D_k(z) at EVERY integer threshold z >= B from the definition (scan each kept path
   for its first window minimum > z), monotonicity, and the identity
   W_k = B*D_k(B) + sum_z D_k(z), where W_k = sum m_1 + sum_u c_k(u) and c_k(u) is
   counted directly as the number of z at which u is recorded.
2. The author's search()/charge() against the forward truth for every candidate u.
3. My own reverse search (DFS, run counter, NO size test) against the forward truth.
Both rules 3x+1 and 3x-1."""
import sys, bisect
from collections import defaultdict
sys.path.insert(0, sys.argv[1])
from record import search, charge

def T(v, s): return (3*v+s)//2 if v & 1 else v//2

def paths(k, s):
    B = 1 << k
    out = []
    for x in range(B//2, B):
        p = [x]; y = x
        while True:
            y = T(y, s)
            if y <= B: break
            p.append(y)
            assert len(p) < 10000
        if len(p) - 1 >= k: out.append(p)
    return out

def gain(k, u, s):
    v = u; m = None
    for _ in range(k):
        v = T(v, s)
        if v <= u: return 0
        m = v if m is None else min(m, v)
    return m - u

def own_search(k, u, z, s, budget=10**7):
    """All (start, depth) with a first sustained crossing recorded at u for threshold z."""
    B = 1 << k
    roots = []; stack = [(u, 0, 0)]; n = 0
    while stack:
        v, d, run = stack.pop()
        if v <= B:
            if B//2 < v < B: roots.append((v, d))
            continue
        n += 1
        if n > budget: raise RuntimeError('budget')
        preds = [2*v]
        if (2*v - s) % 3 == 0 and ((2*v - s)//3) & 1: preds.append((2*v - s)//3)
        for w in preds:
            r = run + 1 if w > z else 0
            if r >= k: continue
            stack.append((w, d+1, r))
    return sorted(roots)

def main(kmax, s):
    for k in range(2, kmax+1):
        B = 1 << k
        P = paths(k, s)
        # window minima, prefix max per path
        data = []
        for p in P:
            n = len(p) - 1
            m = [None] + [min(p[i:i+k]) for i in range(1, n-k+2)]
            pm = []; best = 0
            for i in range(1, len(m)):
                best = max(best, m[i]); pm.append(best)
            data.append((p, m, pm))
        zmax = max([pm[-1] for _, _, pm in data], default=B)
        D = []; c = defaultdict(int); truth = defaultdict(set)
        for z in range(B, zmax+1):
            rec = set()
            for p, m, pm in data:
                i = bisect.bisect_right(pm, z) + 1   # first window index with m_i > z
                if i < len(m):
                    u = p[i-1]
                    if i >= 2:
                        if u not in rec: c[u] += 1   # count each (u, z) once
                        truth[(u, z)].add((p[0], i-1))
                    rec.add(u)
            D.append(len(rec))
        assert D[-1] == 0
        assert all(a >= b for a, b in zip(D, D[1:])), k
        W = sum(m[1] for _, m, _ in data) + sum(c.values())
        assert W == B*D[0] + sum(D), (k, W)
        # compare reverse searches for every u > B with g > 0 below zmax
        nu = nz = 0
        for u in range(B+1, zmax+1):
            g = gain(k, u, s)
            if not g: continue
            nu += 1
            cnt = 0
            lo = u + g - c.get(u, 0)
            zs = range(u, u+g) if k <= 7 else sorted({u, u+g-1, max(u, lo-1), min(u+g-1, lo)})
            for z in zs:
                want = sorted(truth.get((u, z), ()))
                own = own_search(k, u, z, s)
                assert own == want, (k, u, z, own, want)
                if s == 1 or k <= 9:
                    au = search(k, u, z, all_paths=True, sign=s)[0]
                    assert au == want, (k, u, z, au, want)
                if k <= 7: cnt += bool(want)
                else: assert bool(want) == (z >= lo), (k, u, z)
                nz += 1
            if k <= 7: assert cnt == c.get(u, 0)
            else: cnt = c.get(u, 0)
            if s == 1: assert charge(k, u) == cnt
        print(s, k, 'kept', len(P), 'zmax', zmax, 'W', W, 'Dcurve_len', len(D), 'candidates', nu, 'thresholds', nz, 'ok', flush=True)

if __name__ == '__main__':
    main(int(sys.argv[2]), int(sys.argv[3]))
