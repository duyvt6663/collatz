"""Referee sign test: the 3n-1 cycle 5 -> 7 -> 10 -> 5 realizes N134's infinite corollary.
For endpoint X = 7 under T(x) = (3x-1)/2 (odd), x/2 (even), and every horizon N <= 30,
the start on the cycle is the unique continuously winning start, and the initial
winners with all deficits <= 1 are exactly {y} at odd dates and {y, y-1} at even dates
(after the first odd step), the mirror image of N134's {y} / {y, y+1}."""
def T(x): return (3*x-1)//2 if x % 2 else x//2
cyc = [5, 7, 10]
X = 7
layers = [{X: 0}]
for n in range(1, 31):
    L = {}
    for v, a in layers[-1].items():
        L[2*v] = a
        if (2*v+1) % 3 == 0: L[(2*v+1)//3] = a + 1
    layers.append(L)
c = [max(L.values()) for L in layers]
def defs(x, N):
    out, cur = [], x
    for i in range(N+1):
        out.append(c[N-i] - layers[N-i][cur]); cur = T(cur)
    return out
rows = []
for N in range(1, 31):
    W = [x for x, a in layers[N].items() if a == c[N]]
    stable = [x for x in W if max(defs(x, N)) == 0]
    y = cyc[(1 - N) % 3]            # cycle point N steps before 7
    assert stable == [y], (N, stable, y)
    near = sorted(x for x in W if max(defs(x, N)) <= 1)
    rows.append((N, y, near))
    if N >= 3:
        assert near == ([y] if y % 2 else [y - 1, y]), (N, near)
print('3n-1 cycle through 5,7,10: continuous winner and near set at every horizon 1..30 as predicted')
print(rows[:8])
