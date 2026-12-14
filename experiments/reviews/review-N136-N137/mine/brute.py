"""Forward integer brute force for N136 and N137 (independent of the author's code).

usage: python3 brute.py plus|minus XMIN XMAX NMAX [random COUNT SEED]
For each endpoint X and horizon N (1..NMAX) with a continuously winning path y
(a path that is a winner at every date 0..N), list EVERY start x at EVERY date i
that is a winner at i (odd count to X equal to the maximum c_i), compute its
deficits d_m = c_m - (odd count left on x at m) from the definition, and keep
those whose maximum deficit before the first meeting r with y is exactly 2.
Checks:
  N136 necessity  : winning bits b_0..b_{r-1} end with 001010 1^k 01 or 0101010 1^k 01, k>=1
  N136 sufficiency: whenever they do, y_t + 7 (resp. y_t + 5) is a winner at t that first
                    meets y at r with maximum deficit exactly 2
  N137            : x_t = y_t+7 (first), x_t in {y_t+5, 3 y_t+16} (second); all rivals
                    for the same r agree at date r-k-8
  N136 lemma      : the last positive excursion of every such rival reaches 2
For the mirror (3n-1) the predicted values are y_t-7, y_t-5, 3 y_t-16.
"""
import re, sys, random
from collections import Counter, defaultdict

mode = sys.argv[1]; E = 1 if mode == 'plus' else -1
def T(x): return (3*x + E)//2 if x % 2 else x//2
def preds(v):
    out = [2*v]
    if (2*v - E) % 3 == 0 and (2*v - E)//3 % 2 == 1 and (2*v - E)//3 > 0: out.append((2*v - E)//3)
    return out
PAT = re.compile(r'(001010|0101010)(1+)01$')

stats = Counter(); spread = Counter(); maxoff = [0, None]; per_r_max = [0, None]
def run(X, NMAX):
    layers = [{X: 0}]
    for n in range(1, NMAX + 1):
        nxt = {}
        for v, h in layers[-1].items():
            for p in preds(v):
                assert p not in nxt
                nxt[p] = h + (p % 2)
        layers.append(nxt)
    for N in range(1, NMAX + 1):
        c = [max(layers[N - j].values()) for j in range(N + 1)]
        b = [c[j] - c[j + 1] for j in range(N)]
        # continuous winner, built backwards from X
        y = [None]*(N + 1); y[N] = X; ok = True
        for j in range(N - 1, -1, -1):
            cand = [p for p in preds(y[j + 1]) if layers[N - j].get(p) == c[j]]
            if len(cand) != 1: ok = False; break
            y[j] = cand[0]
        if not ok: continue
        stats['horizons with a continuous winner'] += 1
        assert all(y[j] % 2 == b[j] for j in range(N))
        assert '100' not in ''.join(map(str, b))
        rivals = defaultdict(set)
        for i in range(N):
            for x, h in layers[N - i].items():
                if h != c[i] or x == y[i]: continue
                p = [x]
                for m in range(i, N): p.append(T(p[-1]))
                assert p[-1] == X
                r = next(m for m in range(i, N + 1) if p[m - i] == y[m])
                d = [c[m] - layers[N - m][p[m - i]] for m in range(i, r + 1)]
                assert d[0] == 0 and d[-1] == 0 and min(d) >= 0
                if max(d) != 2: continue
                stats['rivals with max deficit 2'] += 1
                # last positive excursion reaches 2
                s = max(m for m in range(len(d) - 1) if d[m] == 0)
                assert max(d[s:]) == 2, (X, N, i, x)
                word = ''.join(map(str, b[:r]))
                mt = PAT.search(word)
                assert mt, (X, N, i, x, word, d)
                k = len(mt.group(2)); t = mt.start(); first = mt.group(1) == '001010'
                assert r - k - 8 == (t if first else t + 1)
                assert i <= t, (X, N, i, t)
                xt = p[t - i]
                if first:
                    assert xt == y[t] + 7*E; stats['first pattern'] += 1
                else:
                    assert xt in (y[t] + 5*E, 3*y[t] + 16*E), (xt, y[t])
                    stats['second pattern, x_t = y_t%+d' % (5*E) if xt == y[t] + 5*E else 'second pattern, x_t = 3y_t%+d' % (16*E)] += 1
                rivals[r].add((i, x, p[r - k - 8 - i]))
                off = abs(x - y[i])
                if off > maxoff[0]: maxoff[:] = [off, (X, N, i, x, y[i])]
        for r, S in rivals.items():
            assert len({v for _, _, v in S}) == 1, (X, N, r, S)
            stats['(endpoint, horizon, r) with rivals'] += 1
            if len(S) > per_r_max[0]: per_r_max[:] = [len(S), (X, N, r, sorted(S))]
        # sufficiency: every match has the witness
        for r in range(1, N + 1):
            mt = PAT.search(''.join(map(str, b[:r])))
            if not mt: continue
            stats['pattern dates'] += 1
            t = mt.start(); w = y[t] + (7 if mt.group(1) == '001010' else 5)*E
            assert layers[N - t].get(w) == c[t], (X, N, r)
            p = [w]
            for m in range(t, r): p.append(T(p[-1]))
            assert p[-1] == y[r] and all(p[m - t] != y[m] for m in range(t, r))
            d = [c[m] - layers[N - m][p[m - t]] for m in range(t, r + 1)]
            assert d[-1] == 0 and max(d) == 2
            assert r in rivals
        if any(r for r in rivals): pass

args = sys.argv[2:]
if len(args) >= 4 and args[3] == 'random':
    rng = random.Random(int(args[5])); xs = [rng.randrange(1, 2**64) for _ in range(int(args[4]))]
else:
    xs = range(int(args[0]), int(args[1]) + 1)
for X in xs: run(X, int(args[2]))
print(mode, sys.argv[2:], dict(stats))
print('largest start offset |x_i - y_i| among deficit-2 rivals:', maxoff)
print('most rivals for one first-meeting date:', per_r_max)
