# Real integer paths, both signs: fraction of dates whose best equal-time rival within t=10 steps gains >= g odd steps.
# Gain = (max odd count over legal inverse words of length 10 ending at x_{i+10}) - (actual odd count on [i, i+10)),
# found by explicit inverse search on integers.  For the first 2000 dates the search runs on the full integer x_{i+10};
# afterwards on the representative (x_{i+10} mod 3^10) + 3^10, after checking on those 2000 dates that both agree
# (this also tests W128's claim that the residue mod 3^t decides legality of every inverse word of length t).
# (a) natural trajectory of a random big integer (parities ~ fair coin): compare with the p=1/2 model law;
# (b) an integer built to follow a prescribed i.i.d. Bernoulli(q) parity word: compare with the W128 (p=q) law.
# Standard errors from 20 contiguous blocks.
import random, math, statistics
q = math.log(2)/math.log(3)
T = 10; M = 3**T; NDATES = 200000; NFULL = 2000

def best_inverse(Y, t, s):
    stack = [(Y, 0, 0)]; best = -1
    while stack:
        v, k, o = stack.pop()
        if k == t:
            best = max(best, o); continue
        stack.append((2*v, k+1, o))
        if (2*v - s) % 3 == 0:
            stack.append(((2*v - s)//3, k+1, o+1))
    return best

def realize(word, s):
    x = 0; y = 0; c = 1
    for j, b in enumerate(word):
        if (y & 1) != b:
            y += c; x += 1 << j
        if b:
            y = (3*y + s)//2; c *= 3
        else:
            y //= 2
    return x

def run_path(x, steps, s):
    bits = []; res = []; full = []
    for i in range(steps + 1):
        res.append(x % M)
        if i < NFULL + T + 1: full.append(x)
        if i == steps: break
        b = x & 1; bits.append(b)
        x = (3*x + s) >> 1 if b else x >> 1
        assert x > M
    return bits, res, full

def gains(bits, res, full, s):
    cache = {}; g_all = []
    pre = [0]
    for b in bits: pre.append(pre[-1] + b)
    for i in range(NDATES):
        a = pre[i+T] - pre[i]
        r = res[i+T]
        if r not in cache: cache[r] = best_inverse(r + M, T, s)
        g = cache[r] - a
        if i < NFULL:
            assert best_inverse(full[i+T], T, s) - a == g
        assert g >= 0
        g_all.append(g)
    out = []
    for k in range(1, 5):
        ind = [1 if g >= k else 0 for g in g_all]
        blocks = [sum(ind[j*NDATES//20:(j+1)*NDATES//20])/(NDATES//20) for j in range(20)]
        out.append((sum(ind)/NDATES, statistics.stdev(blocks)/math.sqrt(20)))
    return out

random.seed(20261214)
for s in (1, -1):
    x0 = random.getrandbits(60000) | (1 << 59999)
    bits, res, full = run_path(x0, NDATES + T, s)
    fr = gains(bits, res, full, s)
    print(f"sign={'+' if s>0 else '-'} natural path, odd share {sum(bits)/len(bits):.4f}: gain>=1..4 = " + '  '.join(f'{100*v:.3f}%±{100*e:.3f}' for v, e in fr))
    word = [1 if random.random() < q else 0 for _ in range(NDATES + T)]
    x0 = realize(word, s) + (1 << len(word)) * (random.getrandbits(64) | 1)
    bits, res, full = run_path(x0, len(word), s)
    assert bits == word
    fr = gains(bits, res, full, s)
    print(f"sign={'+' if s>0 else '-'} q-word path,  odd share {sum(word)/len(word):.4f}: gain>=1..4 = " + '  '.join(f'{100*v:.3f}%±{100*e:.3f}' for v, e in fr))
print("full-integer and residue-representative searches agreed on the first", NFULL, "dates of every path")
