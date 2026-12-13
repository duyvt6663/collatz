"""Cycles of the shortcut map T_k(x) = x/2 (even), (3x+k)/2 (odd) on positive integers.
For each cycle: K odd elements, L steps, minimum M, M/|k|, fraction of odd elements in [M,2M),
mean(M/x) over odd elements, and checks of the lemmas used in REPORT.md:
 (A) Terras separation: odd elements whose next S parity bits agree are congruent mod 2^S;
 (B') odd elements of one cycle that lie in [M,2M) and share their next n odd-step words
     (n with 2^(S_n+1) > M) coincide.
Also: closest return between two visits to [M,2M) (in odd steps).
"""
import math, sys
from math import gcd

def cycles_for(k, xmax, maxsteps=20000, cap=10**18):
    seen = set(); found = {}
    for x0 in range(1, xmax+1):
        if x0 in seen: continue
        path = []; pos = {}; x = x0; ok = True
        for _ in range(maxsteps):
            if x in seen or x in pos: break
            pos[x] = len(path); path.append(x)
            x = x//2 if x % 2 == 0 else (3*x+k)//2
            if x <= 0 or x > cap: ok = False; break
        else:
            ok = False
        if ok and x in pos:
            cyc = path[pos[x]:]
            m = min(cyc)
            found[m] = cyc
        seen.update(path)
    return found

def analyse(k, cyc):
    m = min(cyc); i = cyc.index(m); cyc = cyc[i:] + cyc[:i]
    L = len(cyc)
    odd_idx = [j for j, v in enumerate(cyc) if v % 2]
    odds = [cyc[j] for j in odd_idx]
    K = len(odds)
    M = min(odds)
    low = [v for v in odds if v < 2*M]
    meanMx = sum(M/v for v in odds)/K
    g = 0
    for v in cyc: g = gcd(g, v)
    # parity bits starting at each odd element (cyclic)
    bits = [v % 2 for v in cyc]
    def word(j, nbits):
        return tuple(bits[(j+t) % L] for t in range(nbits))
    # (A) for every pair of odd elements, common prefix length s => congruent mod 2^s
    okA = True
    for a in range(K):
        for b in range(a+1, K):
            ja, jb = odd_idx[a], odd_idx[b]
            s = 0
            while s < L and bits[(ja+s) % L] == bits[(jb+s) % L]: s += 1
            s = min(s, L)
            if (odds[a]-odds[b]) % (2**s) != 0: okA = False
    # (B') low elements with identical next-nbits words where 2^nbits > M must coincide
    nb = M.bit_length() + 1
    okB = True
    if nb <= L:
        ws = {}
        for a in range(K):
            if odds[a] < 2*M:
                w = word(odd_idx[a], nb)
                if w in ws and ws[w] != odds[a]: okB = False
                ws[w] = odds[a]
    # closest return between visits to [M,2M) along odd steps
    lowpos = [a for a in range(K) if odds[a] < 2*M]
    gaps = [ (lowpos[(t+1) % len(lowpos)] - lowpos[t]) % K or K for t in range(len(lowpos))]
    D = L*math.log(2) - K*math.log(3)
    return dict(k=k, K=K, L=L, M=M, Mk=M/abs(k), lowfrac=len(low)/K, meanMx=meanMx,
                gmin=min(gaps), primitive=(gcd(g, abs(k)) == 1), okA=okA, okB=okB, D=D)

if __name__ == '__main__':
    KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 301
    XMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    rows = []
    for k in range(-KMAX, KMAX+1):
        if k % 2 == 0 or k % 3 == 0: continue
        for m, cyc in sorted(cycles_for(k, XMAX).items()):
            rows.append(analyse(k, cyc))
    prim = [r for r in rows if r['primitive']]
    print('cycles', len(rows), 'primitive', len(prim))
    print('lemma A holds on all:', all(r['okA'] for r in rows), '; lemma B\' holds on all:', all(r['okB'] for r in rows))
    big = [r for r in prim if r['lowfrac'] > 0.094]
    print('primitive cycles with lowfrac > 9.4%:', len(big), 'of', len(prim))
    print('primitive cycles with mean(M/x) > 0.0469:', sum(r['meanMx'] > 0.0469 for r in prim))
    print('primitive cycles with two consecutive odd elements in [M,2M):', sum(r['gmin'] == 1 for r in prim if r['K'] > 1))
    print('top 12 primitive cycles by M/|k| :')
    for r in sorted(prim, key=lambda r: -r['Mk'])[:12]:
        print(f"  k={r['k']:5d} K={r['K']:4d} L={r['L']:4d} M={r['M']:7d} M/|k|={r['Mk']:8.2f} lowfrac={r['lowfrac']:.3f} mean(M/x)={r['meanMx']:.3f}")
    print('named small cycles:')
    for r in rows:
        if (r['k'] == -1) or (r['k'] in (1, 5, -5)):
            print(f"  k={r['k']:3d} K={r['K']:3d} L={r['L']:3d} M={r['M']:5d} lowfrac={r['lowfrac']:.3f} mean(M/x)={r['meanMx']:.3f} closest_low_return={r['gmin']} prim={r['primitive']}")
    # correlation: lowfrac vs M/|k| buckets
    import statistics as st
    for lo, hi in ((0, 1), (1, 3), (3, 10), (10, 30), (30, 1e9)):
        s = [r['lowfrac'] for r in prim if lo <= r['Mk'] < hi]
        if s: print(f"  M/|k| in [{lo},{hi}): n={len(s)} median lowfrac={st.median(s):.3f} min={min(s):.3f}")
