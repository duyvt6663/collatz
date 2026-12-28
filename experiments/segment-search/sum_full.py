import re, sys, glob, os
d = sys.argv[1]
pat = re.compile(r"a=(\d+) s=(\d+) b=(\d+) classmax=(\d+) real=(\d+) split=(\d+) \(reached by (\d+)\) W=(\d+) w=(\d+) \| nodes (\d+) leaves (\d+) \(of them start below X0: (\d+)\) \| max class depth (\d+) \| followed singly (\d+), steps (\d+), max depth (\d+) \| failures (\d+)")
rows = {}
for i in range(16):
    t = open(os.path.join(d, f"w{i}.out")).read().strip().split("\n")
    assert len(t) == 2, (i, t)
    m = pat.fullmatch(t[0]); assert m, (i, t[0])
    v = list(map(int, m.groups()))
    assert t[1] == "exit 0", (i, t[1])
    rows[v[8]] = v
assert sorted(rows) == list(range(16)), sorted(rows)
params = {tuple(v[:8]) for v in rows.values()}
print("parameters, equal in all sixteen:", params)
assert len(params) == 1
a, s, b, cm, real, split, reached, W = next(iter(params))
assert (a, s, b, cm, real, split, W) == (2075, 60, 3781, 100, 0, 34, 16)
# how many of the nodes at the split depth each worker is assigned by the hash in seg.c
M = (1 << 64) - 1
assigned = [0] * 16
for i in range(reached):
    h = (i * 0x9E3779B97F4A7C15) & M
    assigned[(h >> 32) % 16] += 1
assert sum(assigned) == reached
tot = [0] * 6
ok = True
for w in range(16):
    v = rows[w]
    nodes, leaves, inadm, mcd, singles, steps, msd, fails = v[9], v[10], v[11], v[12], v[13], v[14], v[15], v[16]
    # each subtree below the split depth is a full binary tree: nodes = 2*leaves - 1
    took = 2 * leaves - nodes if w else reached - (nodes - 2 * leaves)
    flag = "ok" if took == assigned[w] else "MISMATCH"
    ok &= took == assigned[w] and fails == 0
    print(f"w{w:2d} nodes {nodes} leaves {leaves} subtrees by count {took} by hash {assigned[w]} {flag} | class depth {mcd} single depth {msd} failures {fails}")
    for k, x in enumerate((nodes, leaves, inadm, singles, steps, fails)): tot[k] += x
print("total nodes", tot[0], "leaves", tot[1], "leaves with the one number below the bound", tot[2], "followed singly", tot[3], "single steps", tot[4], "failures", tot[5])
print("nodes == 2*leaves:", tot[0] == 2 * tot[1])
print("max single depth", max(v[15] for v in rows.values()), "max class depth", max(v[12] for v in rows.values()))
print("ALL CONSISTENT" if ok and tot[0] == 2 * tot[1] else "INCONSISTENT")
# cpu time
u = r = 0.0
for i in range(16):
    for line in open(os.path.join(d, f"w{i}.err")):
        if line.startswith("user "): u += float(line.split()[1])
        if line.startswith("real "): r = max(r, float(line.split()[1]))
print(f"user seconds summed {u:.0f} ({u/3600:.1f} core-hours), longest worker {r:.0f} s")
