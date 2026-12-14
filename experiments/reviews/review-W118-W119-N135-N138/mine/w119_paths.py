"""Independent real-integer check of W119's pattern theorem, for 3n+1 (e=1) and 3n-1 (e=-1).

Seeds are built from prescribed gap words (1, run, 1, then a free continuation) by 2-adic
lifting. For each seed and horizon the full inverse tree of the endpoint gives exact deficits.
Every run of complete gaps >= 2 bracketed by complete gaps of 1, in which every odd input from
the run start through the run end has deficit 0 and every long gap's W118 merger is observed,
is checked against W119: at most two long gaps; a pair reads 323, 324, 3223 or 3224; a pair
has at least two twos before it; v-1 >= 4B at every long gap start (B = least competing input);
the run's reciprocal weight through its last long-gap start is < 101/128 (pair) or < 1 (single).
The W118 tie v+e is also checked directly at every long gap of a qualifying run.
"""
import itertools, random, sys
from fractions import Fraction as F
from collections import Counter

def T(x, e): return (3*x+e)//2 if x % 2 else x//2

def seed_for(bits, e):
    x0 = 0
    for i, b in enumerate(bits):
        for cand in (x0, x0 + (1 << i)):
            y = cand if cand > 0 else cand + (1 << (len(bits)+1))
            for _ in range(i): y = T(y, e)
            if y % 2 == b:
                x0 = cand; break
        else:
            raise AssertionError
    return x0

def gap_bits(gaps):
    out = []
    for g in gaps: out += [1] + [0]*(g-1)
    return out

def analyse(seed, n, e, stats):
    x = [seed]
    for _ in range(n): x.append(T(x[-1], e))
    X = x[n]
    level = {X: 0}; best = [0]; floor = None
    for _ in range(n):
        nxt = {}
        for y, c in level.items():
            nxt[2*y] = c
            if (2*y - e) % 3 == 0 and ((2*y - e)//3) % 2 == 1 and (2*y-e)//3 > 0:
                nxt[(2*y-e)//3] = c+1
        level = nxt; best.append(max(level.values()))
        m = min(level); floor = m if floor is None else min(floor, m)
    rem = [0]*(n+1)
    for i in range(n-1, -1, -1): rem[i] = rem[i+1] + x[i] % 2
    d = [best[n-i]-rem[i] for i in range(n+1)]
    assert min(d) >= 0 and d[n] == 0
    odd = [i for i in range(n) if x[i] % 2]
    # complete gaps: from odd input odd[k] to odd[k+1]; gap 1 at the last odd needs x[p+1] odd with p+1 <= n
    gaps = [(odd[k], odd[k+1]-odd[k]) for k in range(len(odd)-1)]
    if odd and odd[-1]+1 <= n and x[odd[-1]+1] % 2: gaps.append((odd[-1], 1))
    k = 0
    while k < len(gaps):
        if gaps[k][1] != 1: k += 1; continue
        m = k+1
        while m < len(gaps) and gaps[m][1] >= 2: m += 1
        if m == k+1 or m >= len(gaps):     # empty run, or no closing gap of one
            k = m; continue
        run = gaps[k+1:m]                  # list of (date, length)
        end_date = gaps[m][0]              # start of the closing 1 = end of the run
        starts = [p for p, _ in run] + [end_date]
        k = m
        if any(d[p] != 0 for p in starts): stats[(e, 'run with a losing odd input')] += 1; continue
        ok = True
        for p, g in run:
            if g == 3:
                a = p+3
                while a < n and x[a] % 2: a += 1
                if a+2 > n: ok = False
            elif g == 4:
                if p+5 > n: ok = False
        if not ok:
            stats[(e, 'winning run, a tie not observed')] += 1
            word = ''.join(str(g) for _, g in run)
            longs = [i for i, (_, g) in enumerate(run) if g >= 3]
            if len(longs) > 2 or (len(longs) == 2 and word[longs[0]:longs[1]+1] not in ('323', '324', '3223', '3224')):
                stats[(e, 'UNOBSERVED tie, pattern outside W119: ' + word)] += 1
            continue
        word = ''.join(str(g) for _, g in run)
        longs = [i for i, (_, g) in enumerate(run) if g >= 3]
        stats[(e, 'qualifying run, %d long' % len(longs))] += 1
        for i in longs:
            p, g = run[i]
            assert g in (3, 4) and x[p] % 3 == (1 if e == 1 else 2), (seed, n, word)
            # direct check of the tie u+e over the W118 horizon
            nn = 5 if g == 4 else (a_len(x, p, n, e))
            v, cu, cv = x[p], 0, 0
            yu, yv = x[p], x[p]+e
            for _ in range(nn):
                cu += yu % 2; cv += yv % 2; yu = T(yu, e); yv = T(yv, e)
            assert yu == yv and cu == cv
            assert abs(x[p]-e*1) >= 4*floor if e == 1 else x[p]+1 >= 4*floor
        assert len(longs) <= 2, (seed, n, e, word)
        if len(longs) == 2:
            pat = word[longs[0]:longs[1]+1]
            assert pat in ('323', '324', '3223', '3224'), (seed, n, e, word)
            assert longs[0] >= 2 and set(word[:longs[0]]) == {'2'}, (seed, n, e, word)
            stats[(e, 'pattern '+pat)] += 1
        if longs:
            last = run[longs[-1]][0]
            wt = sum(F(floor, x[p]) for p, _ in run if p <= last)
            assert wt < (F(101, 128) if len(longs) == 2 else 1), (seed, word, wt)
            key = (e, 'max weight/B ratio x1000, %d long' % len(longs))
            stats[key] = max(stats[key], int(1000*wt))

def a_len(x, p, n, e):
    a = p+3
    k = 0
    while x[a] % 2: a += 1; k += 1
    return 5+k

def main():
    random.seed(119)
    stats = Counter()
    words = []
    for a in range(0, 4):
        for L1, L2 in itertools.product((3, 4), repeat=2):
            for r in range(0, 6):
                for b in range(0, 3):
                    words.append([2]*a + [L1] + [2]*r + [L2] + [2]*b)
    for a in range(0, 3):
        for L in itertools.product((3, 4), repeat=3):
            for r1 in range(0, 3):
                for r2 in range(0, 3):
                    words.append([2]*a + [L[0]] + [2]*r1 + [L[1]] + [2]*r2 + [L[2]])
    for _ in range(400):
        words.append([random.choice((2, 2, 2, 3, 4)) for _ in range(random.randint(1, 9))])
    for e in (1, -1):
        for w in words:
            bits = gap_bits([1] + w + [1]) + [1]
            base = seed_for(bits, e)
            L = len(bits)
            for t in range(10):
                seed = base + (t << L)
                if seed <= 0: continue
                for extra in (3, 7):
                    n = L - 1 + extra
                    if n > 34: continue
                    analyse(seed, n, e, stats)
        # the six W119 examples, and their mirror images where they exist
    for k in sorted(stats, key=str): print(k, stats[k])

main()
