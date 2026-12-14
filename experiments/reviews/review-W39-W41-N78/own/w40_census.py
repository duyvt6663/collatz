"""Small-k census for W40's restricted band bound, both signs.
For every k-bit start, follow the stopped path, find record contributors u = v_{i-1}
(m_i > max(m_1..m_{i-1}), i >= 2) in bands j >= 1 (u in [2^(k+j), 2^(k+j+1))), and for each u the
minimum over paths of the number of pairs in the last q_j groups before u.
Checks: (a) every path has >= q_j groups before u; (b) N_{k,j}(r) <= S_k |R_{q,r}|;
(c) u mod 2^k passes the W34 prefix test; (d) u mod 3^q lies in R_{q,r} (own recursion, sign-aware).
Reports how many contributors need r = 0, 1, 2, ... pairs in the last q groups."""
import sys
from collections import deque, defaultdict, Counter
sign = int(sys.argv[1]); ks = range(int(sys.argv[2]), int(sys.argv[3]) + 1)
def T(v): return (3*v + sign)//2 if v & 1 else v//2
def qj(j):
    q = 0
    while 3**q < 2**j: q += 1
    return q
def S(k):
    B = 1 << k; c = Counter({0: 1})
    for s in range(1, k + 1):
        n = Counter()
        for a, w in c.items():
            for b in (0, 1):
                aa = a + b
                if 3**aa * 3*B > 2**s * (3*B - k): n[aa] += w
        c = n
    return sum(c.values())
def passes(u, k):
    B = 1 << k; a = 0; v = u
    for s in range(1, k + 1):
        a += v & 1; v = T(v)
        if not 3**a * 3*B > 2**s * (3*B - k): return False
    return True
Rcache = {}
def R(q, r):
    if (q, r) in Rcache: return Rcache[(q, r)]
    lev = [{0} for _ in range(r + 1)]
    for i in range(1, q + 1):
        m = 3**i; nxt = []
        for b in range(r + 1):
            out = set()
            for e in range(2*b + 2):
                inv = pow(2, -(e + 1), m)
                out.update((3*x + sign) * inv % m for x in lev[b - e//2])
            nxt.append(out)
        lev = nxt
    Rcache[(q, r)] = lev[r]; return lev[r]
for k in ks:
    B = 1 << k; best = {}
    for x in range(B//2 + 1, B, 2):
        p = [x]
        while True:
            y = T(p[-1])
            if y <= B or len(p) > 100000: break
            p.append(y)
        n = len(p)
        if n - 1 < k: continue
        # window minima with a deque
        dq = deque(); mins = {}
        for idx in range(1, n):
            while dq and p[dq[-1]] >= p[idx]: dq.pop()
            dq.append(idx)
            if dq[0] <= idx - k: dq.popleft()
            if idx >= k: mins[idx - k + 1] = p[dq[0]]
        if not mins: continue
        top = mins[1]; es = []; gi = 0
        groups_upto = []   # groups_upto[t] = list of e's for decisions p[0..t-1]
        es = []
        for t in range(0, n):
            groups_upto.append(list(es))
            if p[t] & 1: es.append(0)
            else: es[-1] += 1
        for i in range(2, max(mins) + 1):
            if mins[i] > top:
                u = p[i-1]; top = mins[i]
                j = u.bit_length() - 1 - k
                if j < 1: continue
                q = qj(j); g = groups_upto[i-1]
                assert len(g) >= q, (k, x, u)
                last = sum(e//2 for e in g[-q:])
                if u not in best or last < best[u][1]: best[u] = (j, last)
    dist = Counter(v[1] for v in best.values())
    s = S(k); worst = 0.0; nchk = 0
    byj = defaultdict(list)
    for u, (j, last) in best.items(): byj[j].append((u, last))
    for j, lst in byj.items():
        q = qj(j)
        for r in range(0, 4):
            cnt = sum(1 for u, l in lst if l <= r)
            if cnt == 0: continue
            Rs = R(q, r)
            assert cnt <= s * len(Rs)
            for u, l in lst:
                if l <= r:
                    assert passes(u, k) and (u % 3**q) in Rs, (k, j, r, u)
                    nchk += 1
    tot = len(best)
    print(f"sign {sign:+d} k {k} S_k {s} contributors(j>=1) {tot} min-last-q-pairs distribution {dict(sorted(dist.items()))}"
          f" share_r0 {dist[0]/tot if tot else 0:.3f} share_r<=1 {(dist[0]+dist[1])/tot if tot else 0:.3f} membership_checks {nchk}", flush=True)
