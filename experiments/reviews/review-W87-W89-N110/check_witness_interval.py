"""Referee: toy test of W87's 'repeated use of one witness' step on real trajectories (states distinct before 1).
For a path x_0..x_N with distinct states, a level Hs and depth <= 12: list every w < Hs with T^d(w) = x_e for some
d <= 12 and e <= N-13.  W87 claims (i) all meeting dates e of one w satisfy e - d = const (so they span <= 12 steps)
and (ii) the input dates i that can be charged to w (e - 219 <= i <= e) lie in one interval of <= 232 dates.
Also: (iii) the 3n-1 mirror: any segment with 3^a < 2^n ends strictly below its start (so W87/W89's hypothesis
'endpoint >= start' is empty there), and its cycles through 1, 5, 17 have 3^a > 2^n."""
import random
T = lambda y: (3*y + 1)//2 if y & 1 else y//2
def preds(u):
    out = [2*u]
    if (2*u - 1) % 3 == 0 and (2*u - 1)//3 > 0 and ((2*u - 1)//3) & 1: out.append((2*u - 1)//3)
    return out
random.seed(5)
tot_w = worst_span = worst_int = viol = 0
for trial in range(40):
    x = random.randrange(2**60, 2**61) | 1
    path = [x]
    while path[-1] != 1: path.append(T(path[-1]))
    N = len(path) - 1
    assert len(set(path)) == len(path)
    Hs = sorted(path)[len(path)//3]          # a level that a third of the states lie below
    meet = {}
    for e in range(0, N - 12):
        frontier = [(path[e], 0)]
        while frontier:
            u, d = frontier.pop()
            if u < Hs: meet.setdefault(u, set()).add((e, d))
            if d < 12: frontier += [(p, d + 1) for p in preds(u)]
    for w, s in meet.items():
        tot_w += 1
        if len({e - d for e, d in s}) != 1: viol += 1
        es = [e for e, d in s]
        worst_span = max(worst_span, max(es) - min(es))
        worst_int = max(worst_int, max(es) - (min(es) - 219) + 1)
print("witnesses", tot_w, "violations of e-d=const", viol, "max meeting span", worst_span, "max charged-date interval", worst_int)
Tm = lambda y: (3*y - 1)//2 if y & 1 else y//2
bad = 0
for x in range(1, 20001):
    y, a = x, 0
    for n in range(1, 301):
        a += y & 1; y = Tm(y)
        if 3**a < 2**n and y >= x: bad += 1
print("mirror 3n-1, x<=20000, n<=300: segments with 3^a<2^n and end >= start:", bad)
for c in (1, 5, 17):
    y, n, a = c, 0, 0
    while True:
        a += y & 1; y = Tm(y); n += 1
        if y == c: break
    print("mirror cycle through", c, "n =", n, "a =", a, "3^a > 2^n:", 3**a > 2**n)
