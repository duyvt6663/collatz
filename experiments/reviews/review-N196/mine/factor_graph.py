#!/usr/bin/env python3
"""Independent checks of N196's factor-graph reduction from (2) to (1) (referee review-N196).
On many words (mechanical/Sturmian, Fibonacci, Thue-Morse, period doubling, slot+short-power
concatenations, real Collatz parity words, random words) and many l:
 (a) right extension  p(l+1) <= p(k) + (k-l-1)  for k > l;
 (b) branching vertices (in or out degree >= 2) number at most 2(p(l+1)-p(l)) + 2;
 (c) compressing chains between marked vertices gives slots of total length p(l+1), and the walk
     re-spells w[0:N-l] from the first bits of the traversed vertices;
 (d) Fine-Wilf form of the simple-cycle lemma: at a vertex with two out-edges, the shortest closed
     walks a, b through the two edges satisfy a + b - gcd(a,b) > l - 1 (so a + b > l), i.e. two short
     cycles can never leave one vertex by different edges."""
import random, math
from collections import defaultdict, deque
random.seed(1960)

def p(w, k):
    return len({w[i:i + k] for i in range(len(w) - k + 1)}) if 0 < k <= len(w) else (1 if k == 0 else 0)

def mech(n, rho, phi):
    return ''.join(str(math.floor((i + 1) * rho + phi) - math.floor(i * rho + phi)) for i in range(n))

def fib(n):
    a, b = '0', '01'
    while len(b) < n: a, b = b, b + a
    return b[:n]

def tm(n):
    return ''.join(str(bin(i).count('1') & 1) for i in range(n))

def pd(n):
    return ''.join(str((((i + 1) & -(i + 1)).bit_length() - 1) & 1) for i in range(n))

def slots_word(n):
    U = ''.join(random.choice('01') for _ in range(random.randint(n // 10, n // 4)))
    V = ''.join(random.choice('01') for _ in range(random.randint(n // 10, n // 4)))
    s1 = ''.join(random.choice('01') for _ in range(random.randint(1, 6)))
    s2 = ''.join(random.choice('01') for _ in range(random.randint(1, 6)))
    out = ''
    while len(out) < n:
        out += random.choice([U, V, s1 * random.randint(5, 60), s2 * random.randint(5, 60)])
    return out[:n]

def collatz_word(y, n, d=1):
    s = []
    for _ in range(n):
        s.append(str(y & 1)); y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
    return ''.join(s)

def check(w, l):
    N = len(w)
    stats = {}
    # (a)
    pl1 = p(w, l + 1)
    for k in range(l + 1, min(N, l + 40)):
        if pl1 > p(w, k) + (k - l - 1): stats['a_fail'] = stats.get('a_fail', 0) + 1
    # graph
    out = defaultdict(set); inn = defaultdict(set)
    for i in range(N - l):
        u, v = w[i:i + l], w[i + 1:i + l + 1]
        out[u].add(v); inn[v].add(u)
    verts = {w[i:i + l] for i in range(N - l + 1)}
    branch = {v for v in verts if len(out[v]) >= 2 or len(inn[v]) >= 2}
    if len(branch) > 2 * (pl1 - p(w, l)) + 2: stats['b_fail'] = 1
    # (c) chains
    marked = branch | {w[:l], w[N - l:]}
    walk = [w[i:i + l] for i in range(N - l + 1)]
    chains = {}  # chain start edge -> list of vertices
    for u in marked:
        for v in out[u]:
            path = [u, v]
            while path[-1] not in marked:
                (nx,) = tuple(out[path[-1]])
                path.append(nx)
            chains[(u, v)] = path
    total = sum(len(c) - 1 for c in chains.values())
    if total != pl1: stats['c_len_fail'] = 1
    # re-spell along the walk using chain traversals
    spelled = []; i = 0
    while i < len(walk) - 1:
        if walk[i] not in marked: stats['c_walk_fail'] = 1; break
        c = chains[(walk[i], walk[i + 1])]
        if walk[i:i + len(c)] != c: stats['c_walk_fail'] = 1; break
        spelled += [v[0] for v in c[:-1]]
        i += len(c) - 1
    if ''.join(spelled) != w[:N - l]: stats['c_spell_fail'] = 1
    # (d) Fine-Wilf at branching vertices
    def dist(src, dst):
        dq = deque([(src, 1)]); seen = {src}
        while dq:
            x, dd = dq.popleft()
            if x == dst: return dd
            for y in out[x]:
                if y not in seen: seen.add(y); dq.append((y, dd + 1))
        return None
    minratio = None
    for v in verts:
        if len(out[v]) == 2:
            e1, e2 = tuple(out[v])
            a, b = dist(e1, v), dist(e2, v)
            if a and b:
                if a + b - math.gcd(a, b) < l: stats['d_fail'] = stats.get('d_fail', 0) + 1
                r = (a + b) / l
                minratio = r if minratio is None else min(minratio, r)
    return stats, minratio

words = []
for _ in range(12): words.append(('mechanical', mech(800, random.random(), random.random())))
words += [('fibonacci', fib(1000)), ('thue-morse', tm(1000)), ('period-doubling', pd(1000))]
for _ in range(12): words.append(('slots+powers', slots_word(900)))
for y in (2 ** 60 - 1, 27, 703, 2 ** 40 + 7, -(2 ** 50 + 1), -17 * 2 ** 30 - 17):
    words.append(('collatz' if y > 0 else 'mirror(3x-1)', collatz_word(y, 300)))
for _ in range(6): words.append(('random', ''.join(random.choice('01') for _ in range(700))))
for _ in range(6):  # periodic with long period and short period mixtures
    u = ''.join(random.choice('01') for _ in range(random.randint(2, 30)))
    words.append(('periodic', (u * 2000)[:800]))

fails = defaultdict(int); n_checks = 0; global_min = None; cyc_vertices = 0
for name, w in words:
    N = len(w)
    for l in sorted({3, 5, 8, 13, 21, 34, 55, 89, N // 8, N // 4, N // 3}):
        if l >= N - 2: continue
        st, mr = check(w, l)
        n_checks += 1
        for k_, v in st.items(): fails[k_] += v
        if mr is not None:
            global_min = mr if global_min is None else min(global_min, mr)
print(f'{len(words)} words, {n_checks} (word, l) checks')
print('failures:', dict(fails) if fails else 'none')
print(f'smallest (a+b)/l over all two-way branching vertices with both returns: {global_min:.3f} (lemma needs > 1)')
