"""W34 V on starts drawn from chosen orbits (path records, 2^m-1, a*2^j-1), exact big integers.
For a seed N and level k (B=2^k): the starts are the orbit values x<B with T^i(x)>B for i=1..k
(by the last-exit lemma these are the k-level starts behind every climb of the orbit above B).
V_S = sum of m1(x) over those starts + sum of g_k(u) over the distinct u>B on their stopped paths.
Usage: python3 vrec.py records.txt OUT.tsv"""
import sys
from multiprocessing import Pool

def T(x): return (3 * x + 1) >> 1 if x & 1 else x >> 1

def orbit(n):
    p = [n]
    while p[-1] != 1: p.append(T(p[-1]))
    for _ in range(400): p.append(T(p[-1]))   # 1,2,1,2,... so look-ahead never runs off the end
    return p

def g(p, i, K):   # g_K(p[i]) from the orbit itself
    u = p[i]; mn = None
    for j in range(i + 1, i + K + 1):
        v = p[j]
        if v <= u: return 0
        if mn is None or v < mn: mn = v
    return mn - u

def per_level(p, K):
    B = 1 << K; starts = []; contrib = {}; m1s = 0
    for i in range(len(p) - K - 1):
        if p[i] < B < p[i + 1] and min(p[i + 1:i + K + 1]) > B:
            starts.append(p[i]); m1s += min(p[i + 1:i + K + 1])
            j = i + 1
            while p[j] > B:
                gg = g(p, j, K)
                if gg: contrib[p[j]] = gg
                j += 1
    return starts, m1s, contrib

def work(item):
    label, n = item
    p = orbit(n); top = max(p).bit_length(); out = []
    for K in range(6, top + 1):
        starts, m1s, contrib = per_level(p, K)
        if starts:
            keep = label.startswith('rec') or label.startswith('2^')   # unions only for these (memory)
            V = m1s + sum(contrib.values())
            out.append((label, n, K, len(starts), m1s, contrib if keep else None, starts if keep else None, V))
    return out

def main():
    seeds = []
    for line in open(sys.argv[1]):
        r, n, mx = [int(s) for s in line.split(',')]
        p = orbit(n)
        assert max(p[:p.index(1) + 1]) == mx, (r, n, mx, max(p))
        seeds.append((f"rec{r}", n))
    for m in range(6, 161): seeds.append((f"2^{m}-1", (1 << m) - 1))
    for a in range(3, 64, 2):
        for j in range(3, 101): seeds.append((f"{a}*2^{j}-1", a * (1 << j) - 1))
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 8) as pool:
        res = pool.map(work, seeds, chunksize=4)
    # per seed: max over K of V_S/B^2; union over all seeds of the same family per K
    best = []; union = {}
    for out in res:
        for (label, n, K, ns, m1s, contrib, starts, V) in out:
            B2 = 1 << (2 * K)
            best.append((V / B2, label, n, K, ns, V))
            if contrib is None: continue
            fam = 'records' if label.startswith('rec') else '2^m-1'
            for f in (fam, 'all'):
                U = union.setdefault((f, K), [set(), {}, 0])
                for x in starts:
                    if x not in U[0]: U[0].add(x)
                U[1].update(contrib)
    # union m1: recompute from distinct starts
    with open(sys.argv[2], 'w') as f:
        best.sort(reverse=True)
        f.write("# top 40 single-seed (seed, level) pairs by V_S/B^2\n# V/B^2\tseed\tN\tk\tstarts\n")
        for r in best[:40]: f.write(f"{r[0]:.6f}\t{r[1]}\t{r[2]}\t{r[3]}\t{r[4]}\n")
        for lo in (8, 20, 40, 64):
            sel = [r for r in best if r[3] >= lo][:8]
            f.write(f"# top single-seed pairs with k>={lo}:\n")
            for r in sel: f.write(f"{r[0]:.6f}\t{r[1]}\t{r[2]}\t{r[3]}\t{r[4]}\n")
        f.write(f"# pairs checked: {len(best)}; pairs with V_S > B^2/2 at k>=6: {sum(1 for r in best if 2 * r[5] > (1 << (2 * r[3])))}\n")
        f.write("# union over seeds per level: family\tk\tdistinct starts\tdistinct contributors\tV/B^2\n")
        rows = []
        for (fam, K), (S, C, _) in sorted(union.items(), key=lambda t: (t[0][0], t[0][1])):
            B = 1 << K
            m1s = 0
            for x in S:
                v = x; mn = None
                for _ in range(K):
                    v = T(v); mn = v if mn is None or v < mn else mn
                m1s += mn
            V = m1s + sum(C.values()); rows.append((V / (B * B), fam, K, len(S), len(C)))
            f.write(f"{fam}\t{K}\t{len(S)}\t{len(C)}\t{V / (B * B):.6f}\n")
        rows.sort(reverse=True)
        f.write("# largest union V/B^2: " + "; ".join(f"{r[1]} k={r[2]} {r[0]:.6f}" for r in rows[:6]) + "\n")
        f.write(f"# union levels with V > B^2/2: {sum(1 for r in rows if r[0] > 0.5)}\n")

if __name__ == '__main__':
    main()
