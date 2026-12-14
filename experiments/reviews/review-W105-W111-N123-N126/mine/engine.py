"""My own exact winner-set engine (independent of the author's and the previous referee's code).
Backward layers from an endpoint X: every start y with T^d(y)=X, keeping the max odd count per start
(a start reaching X in exactly d steps has a unique path, so the count is exact).  Exact pruning:
a node at depth d with count c can only matter at depth e>=d if c+(e-d) >= best[e]; best[] is first
bounded from below by a greedy beam pass, then recomputed exactly."""

def T(x, sign=1):
    return (3*x+sign)//2 if x & 1 else x//2

def preds(y, sign=1):
    yield 2*y
    q, r = divmod(2*y-sign, 3)
    if r == 0 and q > 0 and q & 1:
        yield q

def _layers(X, N, sign, keep):
    cur = {X: 0}; out = [cur]
    for d in range(1, N+1):
        nxt = {}
        for y, c in cur.items():
            for p in preds(y, sign):
                cc = c + (p & 1)
                if nxt.get(p, -1) < cc:
                    nxt[p] = cc
        nxt = keep(d, nxt)
        out.append(nxt); cur = nxt
    return out

def winners(X, N, sign=1, beam=10):
    def beamkeep(d, l):
        if not l: return l
        top = max(l.values()); return {p: c for p, c in l.items() if c >= top-beam}
    lo = [max(l.values()) for l in _layers(X, N, sign, beamkeep)]
    thr = [min(lo[e]-(e-d) for e in range(d, N+1)) for d in range(N+1)]
    L = _layers(X, N, sign, lambda d, l: {p: c for p, c in l.items() if c >= thr[d]})
    best = [max(l.values()) for l in L]
    return best, [{y for y, c in l.items() if c == best[d]} for d, l in enumerate(L)]

def realize(bits, sign=1, extra=0):
    """Least positive x (plus extra * 2^len) whose first len(bits) parities are bits, built bit by bit
    by 2-adic lifting and forward iteration (no closed formula)."""
    x = 0
    for n in range(1, len(bits)+1):
        for cand in (x, x + (1 << (n-1))):
            y = cand if cand > 0 else cand + (1 << n)
            ok = True; z = y
            for b in bits[:n]:
                if (z & 1) != b: ok = False; break
                z = T(z, sign)
            if ok: x = cand; break
        else:
            raise AssertionError('lift failed')
    x = x if x > 0 else (1 << len(bits))
    return x + extra * (1 << len(bits))

def run(x, n, sign=1):
    bits = []; 
    for _ in range(n):
        bits.append(x & 1); x = T(x, sign)
    return bits, x
