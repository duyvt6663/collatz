"""Sign test: on the 3n-1 cycle 5 -> 7 -> 10 -> 5 every odd date wins at every horizon up to 30
(endpoint 7), and its gap word is 1,2,1,2,... : runs of a single two bracketed by ones, no long gaps.
So the local W119 constraints are met forever by a bounded mirror orbit."""
def T(x): return (3*x-1)//2 if x % 2 else x//2
ok = 0
for n in range(1, 31):
    # start so that the path ends at 7 after n steps, staying on the cycle
    cyc = [5, 7, 10]
    start = cyc[(1 - n) % 3]
    x = [start]
    for _ in range(n): x.append(T(x[-1]))
    assert x[-1] == 7
    level = {7: 0}; best = [0]
    for _ in range(n):
        nxt = {}
        for y, c in level.items():
            nxt[2*y] = c
            if (2*y+1) % 3 == 0 and ((2*y+1)//3) % 2: nxt[(2*y+1)//3] = c+1
        level = nxt; best.append(max(level.values()))
    rem = [0]*(n+1)
    for i in range(n-1, -1, -1): rem[i] = rem[i+1] + x[i] % 2
    d = [best[n-i]-rem[i] for i in range(n+1)]
    assert all(v == 0 for v in d), (n, d)
    ok += 1
print('mirror cycle wins at every date for', ok, 'horizons; gap word 1,2 repeating')
