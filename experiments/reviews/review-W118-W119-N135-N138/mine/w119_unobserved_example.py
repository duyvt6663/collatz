"""Boundary example for W119: when the last long gap's W118 merger lies beyond the horizon,
a bracketed run with every odd input winning can hold three long gaps (or a 4 followed by a 3).
Prints the first seed found for each target run word, with the horizon and the deficits."""
def T(x): return (3*x+1)//2 if x % 2 else x//2
def seed_for(bits):
    x0 = 0
    for i, b in enumerate(bits):
        for cand in (x0, x0 + (1 << i)):
            y = cand if cand > 0 else cand + (1 << (len(bits)+1))
            for _ in range(i): y = T(y)
            if y % 2 == b: x0 = cand; break
    return x0
def gap_bits(g):
    out = []
    for v in g: out += [1]+[0]*(v-1)
    return out
def deficits(seed, n):
    x = [seed]
    for _ in range(n): x.append(T(x[-1]))
    level = {x[n]: 0}; best = [0]
    for _ in range(n):
        nxt = {}
        for y, c in level.items():
            nxt[2*y] = c
            if y % 3 == 2: nxt[(2*y-1)//3] = c+1
        level = nxt; best.append(max(level.values()))
    rem = [0]*(n+1)
    for i in range(n-1, -1, -1): rem[i] = rem[i+1] + x[i] % 2
    return x, [best[n-i]-rem[i] for i in range(n+1)]
for run in ([2, 2, 3, 2, 3, 2, 3], [2, 4, 3]):
    bits = gap_bits([1]+run+[1]) + [1]
    L = len(bits); base = seed_for(bits)
    found = False
    for t in range(200):
        seed = base + (t << L)
        n = L - 1           # horizon: the state after the closing gap of one
        x, d = deficits(seed, n)
        starts = [sum(([1]+run)[:i]) for i in range(1, len(run)+2)]
        if all(d[p] == 0 for p in starts):
            # observation of the last long gap's merger (length three: through a+2)
            p = starts[len(run)-1]; a = p+3
            while a < n and x[a] % 2: a += 1
            print('run', ''.join(map(str, run)), 'seed', seed, 'horizon', n,
                  'odd-start deficits', [d[q] for q in starts],
                  'last merger observed:', a+2 <= n)
            found = True; break
    assert found
