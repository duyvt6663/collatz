"""Independent check of the factor-graph step of N173 (also used in N178, N186) on finite words.
For a prefix w and scale n: choose m in [n/2, n-1] minimizing s(m) = p(m+1)-p(m) (finite-word counts);
build the Rauzy graph of the actual walk; mark ends and vertices with in- or out-degree != 1;
compress; then check
  (a) #marked <= 2*s(m) + 4 (degree-excess count),
  (b) compressed edges spell the walk and their total length = number of distinct (m+1)-factors,
  (c) Fine-Wilf: two return cycles at a vertex leaving by different edges have d + e - gcd(d,e) > m,
  (d) every strongly connected component made of 'short' compressed edges (length < m/(2*#marked)) that contains a
      cycle is a single simple cycle.
Words: Fibonacci, Thue-Morse, period doubling, Rudin-Shapiro, mechanical slope log_3 2, a Collatz prefix."""
import sys, math, random
from math import gcd
from collections import defaultdict
from common import *

def analyse(w, n):
    N = len(w)
    best = None
    for m in range(max(1, n//2), n):
        s = factors(w, m+1) - factors(w, m)
        if best is None or s < best[0]: best = (s, m)
    s, m = best
    verts = [tuple(w[i:i+m]) for i in range(N-m+1)]
    out, inn = defaultdict(set), defaultdict(set)
    for i in range(len(verts)-1):
        out[verts[i]].add(verts[i+1]); inn[verts[i+1]].add(verts[i])
    V = set(verts)
    marked = {v for v in V if len(out[v]) != 1 or len(inn[v]) != 1} | {verts[0], verts[-1]}
    assert len(marked) <= 2*s + 4, (len(marked), s)
    # compress: follow each out-edge of a marked vertex to the next marked vertex
    comp = {}
    for v in marked:
        for u in out[v]:
            path = [v, u]
            while path[-1] not in marked:
                (nx,) = out[path[-1]]
                path.append(nx)
                assert len(path) <= len(V) + 2
            comp[(v, u)] = path
    total = sum(len(p)-1 for p in comp.values())
    assert total == factors(w, m+1), (total, factors(w, m+1))
    # (b) walk = concatenation of compressed edges
    i = 0
    while i < len(verts)-1:
        p = comp[(verts[i], verts[i+1])]
        assert verts[i:i+len(p)] == p
        i += len(p)-1
    # (c) Fine-Wilf on return cycles in the original Rauzy graph (BFS shortest return via each edge)
    fw_tests = 0
    for v in V:
        if len(out[v]) < 2: continue
        rets = []
        for u in out[v]:
            dist = {u: 1}; frontier = [u]; found = None
            while frontier and found is None:
                nf = []
                for a in frontier:
                    for b in out[a]:
                        if b == v: found = dist[a] + 1; break
                        if b not in dist: dist[b] = dist[a]+1; nf.append(b)
                    if found: break
                frontier = nf
            if found: rets.append(found)
        for a in range(len(rets)):
            for b in range(a+1, len(rets)):
                d, e = rets[a], rets[b]
                fw_tests += 1
                assert d + e - gcd(d, e) > m, (d, e, m)
    # (d) short-edge SCCs
    # a simple cycle of short edges uses at most len(marked) edges, so two such cycles have d+e < m
    short = [(k, p) for k, p in comp.items() if len(p)-1 < m/(2*len(marked))]
    g = defaultdict(list)
    for (a, b), p in short: g[a].append(p[-1])
    # Tarjan-free: brute reachability on the small compressed graph
    nodes = list(marked)
    reach = {a: set() for a in nodes}
    for a in nodes:
        st = list(g[a])
        while st:
            b = st.pop()
            if b in reach[a]: continue
            reach[a].add(b); st.extend(g[b])
    bad = 0
    for a in nodes:
        if a in reach[a]:
            # within its SCC, out-degree along short edges must be 1
            scc_out = [b for b in g[a] if a in reach[b] or b == a]
            if len(scc_out) > 1: bad += 1
    assert bad == 0
    return dict(m=m, s=s, marked=len(marked), compressed=len(comp), fw=fw_tests, short=len(short))

if __name__ == "__main__":
    L = 6000
    x = 2**200 + 12345
    words = {
        'fibonacci': fibonacci_word(L), 'thue-morse': thue_morse(L), 'period-doubling': period_doubling(L),
        'rudin-shapiro': rudin_shapiro(L), 'mechanical log3(2)': mechanical(L, math.log(2)/math.log(3), 0.3),
        'collatz 2^200+12345': parity_word(x, L)[0],
    }
    for name, w in words.items():
        for n in (16, 40, 100):
            r = analyse(w, n)
            print(f"{name:22s} n={n:3d} m={r['m']:3d} s(m)={r['s']:4d} marked={r['marked']:5d} "
                  f"compressed edges={r['compressed']:5d} short={r['short']:4d} Fine-Wilf pairs={r['fw']:5d}  OK")
