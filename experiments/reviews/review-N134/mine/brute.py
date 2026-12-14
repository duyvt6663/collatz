"""Independent exhaustive check of N134 (referee, 14 Dec 2026).

For every endpoint X <= XMAX and horizon N <= NMAX it builds the full inverse
tree of X (all positive starts reaching X in exactly n steps, with odd counts),
computes the deficit of every start at every date directly from the definition,
and checks:
  A. exact classification: initial winners with all deficits <= 1 are EXACTLY
     {y} + {y+s*1 if b starts 0 1^k 01} + {y+s*2 if b starts 00 1^k 01}
     whenever a continuously winning start y exists (s = +1 for 3n+1, -1 for 3n-1);
  B. replacement criterion on every unit-deficit excursion of every path:
     a winning-throughout path to the same x_r exists  <=>  x's word is 1 1^k 00,
     and then its start is x_s - s;
  C. extension lemma: for every INITIAL winner (any deficits) and every
     replaceable unit excursion starting at s >= 2, the replacement cannot be
     extended as a winning path to date s-2; and the hypothesis
     (x_s not = 0 mod 3, or d_{s-1} = 0) always holds;
  D. divisibility: after two zero bits of b every winner is = 0 mod 3;
  E. no 100 on any continuously winning path.
Usage: python3 brute.py [plus|minus] XMAX NMAX
"""
import sys, re
from collections import Counter

SIGN = sys.argv[1] if len(sys.argv) > 1 else 'plus'
XMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 512
NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 26
SEED = int(sys.argv[4]) if len(sys.argv) > 4 else None   # optional: 400 random X below 2^64
e = 1 if SIGN == 'plus' else -1          # 3x+e

def T(x):
    return (3*x+e)//2 if x % 2 else x//2

def preds(v):
    out = [2*v]
    if (2*v - e) % 3 == 0:
        w = (2*v - e)//3
        if w > 0 and w % 2 == 1:
            out.append(w)
    return out

stats = Counter()
offset_by_maxdef = Counter()
first_big = None
import random
_rng = random.Random(SEED)
XS = range(1, XMAX+1) if SEED is None else [_rng.randrange(1, 2**64) for _ in range(400)]
for X in XS:
    layers = [{X: 0}]                    # layers[n][start] = odd count of the n-step path
    for n in range(1, NMAX+1):
        L = {}
        for v, a in layers[-1].items():
            for w in preds(v):
                assert w not in L
                L[w] = a + (w % 2)
        layers.append(L)
    c = [max(L.values()) for L in layers]          # c[n] = best count at depth n
    winners = [{x for x, a in L.items() if a == c[n]} for n, L in enumerate(layers)]
    def defs(x, N):
        # deficits d_0..d_N of the path from x at horizon N (date i <-> depth N-i)
        d, cur = [], x
        for i in range(N+1):
            d.append(c[N-i] - layers[N-i][cur])
            cur = T(cur) if i < N else cur
        return d
    def traj(x, N):
        p = [x]
        for _ in range(N): p.append(T(p[-1]))
        return p
    # B: replacement criterion, on every path at maximal depth (contains every stretch)
    N = NMAX
    bits = [c[N-i] - c[N-i-1] for i in range(N)]   # b_i at horizon N
    for x in layers[N]:
        d = defs(x, N); p = traj(x, N)
        for s in range(N):
            if d[s] != 0: continue
            r = s+1
            while r <= N and d[r] == 1: r += 1
            if r == s+1 or r > N or d[r] != 0: continue
            # backward b-chain from x_r
            v, ok = p[r], True
            for i in range(r-1, s-1, -1):
                if bits[i] == 0: v = 2*v
                elif (2*v - e) % 3 == 0 and (2*v-e)//3 > 0: v = (2*v-e)//3
                else: ok = False; break
            word = ''.join(str(q % 2) for q in p[s:r])
            pattern = re.fullmatch(r'11*00', word) is not None
            assert ok == pattern, (X, N, s, r, word)
            if ok:
                assert v == p[s] - e and v in winners[N-s]
                stats['B replaceable'] += 1
            else:
                stats['B not replaceable'] += 1
    for N in range(1, NMAX+1):
        bits = [c[N-i] - c[N-i-1] for i in range(N)]
        bstr = ''.join(map(str, bits))
        # D: two zero bits -> winners divisible by 3
        for i in range(2, N+1):
            if bits[i-1] == 0 and bits[i-2] == 0:
                assert all(w % 3 == 0 for w in winners[N-i]), (X, N, i)
                stats['D dates'] += 1
        stable = [x for x in winners[N] if all(d == 0 for d in defs(x, N))]
        assert len(stable) <= 1
        # C: extension lemma for every initial winner
        for x in winners[N]:
            d = defs(x, N); p = traj(x, N)
            for s in range(N):
                if d[s] != 0 or s+1 > N or d[s+1] != 1: continue
                r = s+1
                while r <= N and d[r] == 1: r += 1
                if r > N or d[r] != 0: continue
                word = ''.join(str(q % 2) for q in p[s:r])
                if not re.fullmatch(r'11*00', word): continue
                ys = p[s] - e
                if s >= 2:
                    assert p[s] % 3 != 0 or d[s-1] == 0, (X, N, s)
                    v, ok = ys, True
                    for i in (s-1, s-2):
                        if bits[i] == 0: v = 2*v
                        elif (2*v-e) % 3 == 0 and (2*v-e)//3 > 0: v = (2*v-e)//3
                        else: ok = False; break
                    assert not ok, (X, N, s, x)
                    stats['C excursions at s>=2'] += 1
        if not stable: continue
        y = stable[0]
        # E: no 100 on a continuously winning path
        assert '100' not in bstr
        # A: exact classification
        near = {x for x in winners[N] if max(defs(x, N)) <= 1}
        pred = {y}
        if re.match(r'01*01', bstr): pred.add(y + e)
        if re.match(r'001*01', bstr): pred.add(y + 2*e)
        assert near == pred, (X, N, near, pred)
        stats['A cases'] += 1
        stats['A offsets ' + str(tuple(sorted((x - y)*e for x in near)))] += 1
        # how far can offsets go once deficits of two are allowed?
        for x in winners[N]:
            md = max(defs(x, N))
            offset_by_maxdef[(md, abs(x - y))] += 1
            if md == 2 and abs(x-y) > 2 and first_big is None:
                first_big = (X, N, y, x, defs(x, N))
print(SIGN, 'XMAX', XMAX, 'NMAX', NMAX, 'random seed', SEED)
for k in sorted(stats): print(' ', k, stats[k])
print('  max offset with max deficit <= 1:', max(o for (md,o) in offset_by_maxdef if md <= 1))
print('  max offset with max deficit == 2:', max((o for (md,o) in offset_by_maxdef if md == 2), default=None))
print('  first (X,N) found with deficit-2 offset > 2 (in the order X is scanned):', first_big)
print('ALL ASSERTIONS PASSED')
