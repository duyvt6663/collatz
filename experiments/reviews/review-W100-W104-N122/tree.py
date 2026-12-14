"""Independent engine: exact winner sets for all inverse paths of a given depth to an endpoint,
for 3n+1 (sign=+1) or the 3n-1 mirror (sign=-1).  Two passes: a beam pass gives lower bounds
C1[d] on the best odd count; the second pass prunes only nodes that provably can never reach a
best count at any depth (count + remaining steps < C1), so its winner sets are exact."""

def T(x, sign=1):
    return (3*x+sign)//2 if x & 1 else x//2

def preds(y, sign=1):
    out = [2*y]
    q, r = divmod(2*y - sign, 3)
    if r == 0 and q > 0:
        out.append(q)          # q is odd automatically (2y-sign is odd)
    return out

def layers(X, N, sign=1, beam=None, thr=None):
    """Return list of dicts {state: oddcount} for depths 0..N (pruned by thr if given)."""
    cur = {X: 0}
    out = [cur]
    for d in range(1, N+1):
        nxt = {}
        for y, c in cur.items():
            for p in preds(y, sign):
                cc = c + (p & 1)
                if nxt.get(p, -1) < cc:
                    nxt[p] = cc
        if thr is not None:
            nxt = {p: c for p, c in nxt.items() if c >= thr[d]}
        elif beam is not None and nxt:
            top = max(nxt.values())
            nxt = {p: c for p, c in nxt.items() if c >= top - beam}
        out.append(nxt)
        cur = nxt
    return out

def exact_winners(X, N, sign=1, beam=12):
    L1 = layers(X, N, sign, beam=beam)
    C1 = [max(l.values()) for l in L1]
    # node at depth d with count c can matter only if c + (d'-d) >= C1[d'] for some d' >= d
    thr = [min(C1[e] - (e - d) for e in range(d, N+1)) for d in range(N+1)]
    L2 = layers(X, N, sign, thr=thr)
    C = [max(l.values()) for l in L2]
    assert all(a >= b for a, b in zip(C, C1))
    M = [{y for y, c in l.items() if c == C[d]} for d, l in enumerate(L2)]
    return C, M, max(len(l) for l in L2)

def switches(M, sign=1):
    """Greedy top-down: minimum number of restarts for a chain of winners from depth N to 0."""
    N = len(M) - 1
    S = set(M[N]); k = 0; where = []
    for n in range(N, 0, -1):
        S = {T(x, sign) for x in S} & M[n-1]
        if not S:
            k += 1; where.append(n-1); S = set(M[n-1])
    return k, where
