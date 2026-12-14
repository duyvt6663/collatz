"""Validate own backward search against forward truth for small k, both signs, and push the
total pair budget at the top crossing higher."""
import sys, time
import w40_backward as W

def first(x, k, z, T):
    B = 1 << k; y = x; run = 0; src = None; seen = set(); t = 0
    p = [x]
    while True:
        if run == 0: src_t = t
        y = T(y); t += 1; p.append(y)
        if y <= B: return None
        run = run + 1 if y > z else 0
        if run == k: return p[src_t], p[:src_t+1]
        if t > 100000: raise RuntimeError

def pairs_of(p):
    es = []
    for v in p[:-1]:
        if v & 1: es.append(0)
        else: es[-1] += 1
    return sum(e//2 for e in es)

for sign in (1, -1):
    W.SIGN = sign
    T = W.T
    checks = 0
    for k in range(5, 12):
        B = 1 << k
        for n in range(k+1, k+5):
            z = 1 << n
            truth = {}
            for x in range(B//2 + 1, B):
                res = first(x, k, z, T)
                if res is None: continue
                u, p = res
                truth.setdefault(u, {}).setdefault(x, pairs_of(p))
            # candidates: every odd u in (B, z] whose next k values exceed z
            for u in range(B+1, z+1, 2):
                w = u; ok = True
                for _ in range(k):
                    w = T(w)
                    if w <= z: ok = False; break
                if not ok: continue
                for r in range(4):
                    got, _ = W.sources(k, u, z, r)
                    exp = sorted(x for x, pr in truth.get(u, {}).items() if pr <= r)
                    assert got == exp, (sign, k, n, u, r, got, exp)
                    checks += 1
    print('sign', sign, 'small-k validation passed:', checks, '(u,z,r) checks', flush=True)

W.SIGN = 1
for r in range(6, 9):
    t0 = time.time()
    s, n = W.sources(29, 4306176991842799, 1 << 52, r)
    print('top crossing, total pair budget', r, '->', s, 'nodes', n, '%.1fs' % (time.time()-t0), flush=True)
