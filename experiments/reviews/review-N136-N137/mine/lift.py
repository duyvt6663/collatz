"""Check N136's depth-40 example and its 3^21 lift by building the full inverse tree.

For X = 2 + 3^21 t (t = 0, 1, 2, 12345, 10^30+7) and horizon 40: compute every start,
its odd count, the maxima c_j, whether the lift of the path from 2 is a winner at every
date, and the complete list of date-0 winners whose deficit stays <= 2 to the end.
"""
def T(x): return (3*x+1)//2 if x % 2 else x//2
N = 40
base = [2, 3, 7, 9, 39, 123, 219, 519]
ref = None
for t in (0, 1, 2, 12345, 10**30 + 7):
    X = 2 + 3**21 * t
    layers = [{X: 0}]
    for n in range(N):
        nxt = {}
        for v, h in layers[-1].items():
            nxt[2*v] = h
            if v % 3 == 2: nxt[(2*v - 1)//3] = h + 1
        layers.append(nxt)
    c = [max(layers[N - j].values()) for j in range(N + 1)]
    lift = lambda x: x + 3 * 2**40 * t
    # path of the lifted reference
    y = [lift(2)]
    for _ in range(N): y.append(T(y[-1]))
    assert y[-1] == X
    cont = all(layers[N - j][y[j]] == c[j] for j in range(N + 1))
    def deficits(x):
        p = [x]
        for _ in range(N): p.append(T(p[-1]))
        assert p[-1] == X
        return [c[j] - layers[N - j][p[j]] for j in range(N + 1)], p
    near = []
    for x, h in layers[N].items():
        if h != c[0]: continue
        d, p = deficits(x)
        if max(d) <= 2:
            r = next(j for j in range(N + 1) if p[j] == y[j])
            near.append((x - y[0], max(d), r))
    near.sort()
    lifted_ok = all(deficits(lift(x))[0] == deficits(x + 0)[0] if t == 0 else True for x in base)
    if t == 0:
        ref = {x: deficits(x)[0] for x in base}
    else:
        assert all(deficits(lift(x))[0] == ref[x] for x in base)
    print('t=%s: c_0=%d, lifted 2 wins at every date: %s, number of starts %d,' % (t if t < 10**6 else '10^30+7', c[0], cont, len(layers[N])))
    print('   date-0 winners with all deficits <= 2 (offset from y, max deficit, first meeting date):', near)
