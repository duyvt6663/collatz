"""Own checks at 29 bits: the 479,707,247 path, and an independent reverse search
(DFS, own size test written from the W36 inequality T(v)+1 <= 3/2 (v+1)) on the 22
high contributors at their decisive thresholds."""
import sys, time
k = 29; B = 1 << k
def T(v): return (3*v+1)//2 if v & 1 else v//2
def gain(u):
    v = u; m = None
    for _ in range(k):
        v = T(v)
        if v <= u: return 0
        m = v if m is None else min(m, v)
    return m - u
def rsearch(u, z, budget=5*10**6):
    """Return (first source found or None, nodes). Exhaustive when None."""
    stack = [(u, 0, 0)]; nodes = 0
    while stack:
        v, d, run = stack.pop()
        if v <= B:
            if B//2 < v < B: return (v, d), nodes
            continue
        if v % 3 == 0: continue
        nodes += 1
        if nodes > budget: raise RuntimeError('budget')
        preds = [2*v] + ([(2*v-1)//3] if v % 3 == 2 else [])
        for w in preds:
            r = run + 1 if w > z else 0
            if r >= k: continue
            # nearest earlier value <= z lies within k-r steps: w+1 <= (3/2)^(k-r) (z+1)
            if r and (w+1) * 2**(k-r) > (z+1) * 3**(k-r): continue
            stack.append((w, d+1, r))
    return None, nodes

x = 479707247; path = [x]
while path[-1] != 1: path.append(T(path[-1]))
pos = {}
for i, v in enumerate(path): pos.setdefault(v, i)
for s in (68, 69, 72, 73, 147, 148, 151): print('step', s, path[s], 'gain', gain(path[s]))
print('first value <= 2^29 after start at step', next(i for i in range(1, len(path)) if path[i] <= B), '; peak', max(path), 'at step', path.index(max(path)))
high = [tuple(map(int, l.split())) for l in open(sys.argv[1]) if not l.startswith('D ')]
assert len(high) == 22
def witness(x, u, z):
    """Forward check: x is a 29-bit start whose stopped path reaches u with no earlier
    run of k values > z, and the k values after u exceed z."""
    v = x; run = 0; t = 0
    while v != u:
        v = T(v); t += 1
        assert v > B
        run = run + 1 if v > z else 0
        assert run < k
    assert u <= z and all(w > z for w in [T(u)] + [None]*0) 
    w = u
    for _ in range(k):
        w = T(w); assert w > z
    return t
srcs = {}
for line in open(sys.argv[2]):
    parts = line.split()
    if len(parts) >= 3 and parts[2].startswith('[('):
        srcs[int(parts[0])] = int(parts[2].strip('[(,'))
for u, g, c in high:
    assert gain(u) == g
    if c:
        x = srcs[u]; t = witness(x, u, u)
        print(u, 'credit', c, '| forward witness from', x, 'at step', t, 'valid at z=u (hence for all z in [u,u+g))', flush=True)
    else:
        t0 = time.time(); src, n = rsearch(u, u+g-1)
        print(u, 'credit 0 | step', pos.get(u), 'on the 479707247 path | own exhaustive DFS at z=u+g-1 ->', src, 'nodes', n, '%.1fs' % (time.time()-t0), flush=True)
        assert src is None
