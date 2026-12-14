"""Independent checks of W108 (no-22 family): exact winner sets, the offset state machine, the 21-gap example,
the U/V triples, and the 3n-1 mirror."""
import random, sys
from engine import winners, realize, run, T

def gaps_to_bits(g):
    return [b for t in g for b in [1] + [0]*(t-1)]

def check_path(g, extra, sign=1, verbose=False):
    bits = gaps_to_bits(g) + [1]            # odd endpoint required
    x = realize(bits, sign, extra)
    path = [x]
    for _ in range(len(bits)-1):
        path.append(T(path[-1], sign))
    N = len(bits) - 1                        # endpoint = path[N], odd
    best, M = winners(path[N], N, sign)
    bad = []
    for i in range(N):                       # date i, depth N-i
        Mi = M[N-i]; xi = path[i]
        if xi & 1:
            ok = Mi == {xi}
        else:
            ok = xi in Mi and Mi <= {xi, xi + sign}
        if not ok: bad.append((i, xi, sorted(Mi)))
    return N, bad, path

random.seed(108)
def rand_word(n, alphabet_rule):
    g = []
    while len(g) < n:
        t = random.choice([1, 2])
        if t == 2 and g and g[-1] == 2: t = 1
        g.append(t)
    return g

total = 0; fails = 0; evenpairs = 0
for trial in range(200):
    g = rand_word(random.randint(14, 40), None)
    N, bad, path = check_path(g, random.randint(0, 10**6))
    total += N; fails += len(bad)
print('no-22 family: paths 200 (14-40 gaps), dates checked', total, 'violations', fails)

# U/V triples (W108 last section, W111 family)
U, V = (1, 1, 2), (1, 2, 1)
tot = 0; fl = 0
for trial in range(30):
    g = [t for _ in range(random.randint(4, 7)) for t in random.choice([U, V])]
    N, bad, path = check_path(g, random.randint(0, 10**9))
    tot += N; fl += len(bad)
print('U/V words: paths 30, dates checked', tot, 'violations', fl)

# control: allowing 22 breaks the singleton/pair law somewhere (should find violations quickly)
viol = 0
for trial in range(40):
    g = [random.choice([1, 2]) for _ in range(20)]
    if all(not (a == 2 and b == 2) for a, b in zip(g, g[1:])): continue
    N, bad, path = check_path(g, random.randint(0, 10**6))
    viol += bool(bad)
print('control words containing 22: paths with some date violating the law', viol)

# the 21-gap sharpness example, by plain forward iteration
def fw(x, g):
    odd = steps = 0
    for t in g:
        assert x & 1
        x = 3*x + 1; steps += 1; odd += 1
        for _ in range(t):
            assert x % 2 == 0; x //= 2
        steps += t - 1
        steps += 0
    return x, odd
act = [int(c) for c in '212121221221212121221']
riv = [int(c) for c in '111111111121121221433']
xa, xr = 9174765561, 4587382783
ea, oa = fw(xa, act); er, orr = fw(xr, riv)
print('21-gap example: endpoints', ea, er, 'odd counts', oa, orr, 'steps', sum(act), sum(riv),
      '222 in actual:', '222' in '212121221221212121221', 'rival start = (x+5)/2:', xr == (xa+5)//2)

# offset state machine: forward rule from W108, all states reachable from the starting states,
# with the two proven bounds z < 7 everywhere and z < 5 before an actual gap 1, no 22 in the actual gaps.
from fractions import Fraction as F
def successors(h, c, prev):
    for t in ([1] if prev == 2 else [1, 2]):
        if F(c, 2**h) >= 5 and t == 1: continue
        val = 3*c + 1 - 2**h
        for s in range(1, h + t + 1):
            H = h + t - s
            if val < 0 or val % (2**s): continue
            C = val // 2**s
            if H == 0 and C % 2: continue
            if H > 0 and C % 2 == 0: continue
            if F(C, 2**H) >= 7: continue
            yield (H, C, t)
def explore(starts, hmax=40):
    seen = set(); todo = list(starts); reached_zero = False
    while todo:
        st = todo.pop()
        if st in seen or st[0] > hmax: continue
        seen.add(st)
        for nx in successors(*st):
            if nx[0] == 0 and nx[1] == 0: reached_zero = True
            todo.append(nx)
    return seen, reached_zero
starts = [(0, c, p) for c in (2, 4, 6) for p in (1, 2)]
seen, z = explore(starts)
fam = all((c == 2 and h == 0) or (h == 1 and c == 3) or (h == 0 and c == 4) or c == 7*2**h - 1 or c == 5*2**h - 1
          for h, c, p in seen)
print('odd-date offsets: states reached', len(seen), 'reach (0,0):', z, 'all in predicted families:', fam)
starts = [(1, c, 2) for c in (3, 5, 7, 9)]      # even date: delay 1, previous actual gap 2
seen2, z2 = explore(starts)
print('even-date offsets c=3,5,7,9: states', len(seen2), 'reach (0,0):', z2)
seen3, z3 = explore([(1, 1, 2)])
print('even-date offset c=1 (the adjacent winner): reaches (0,0):', z3)

# mirror: 3n-1 loop 5 -> 7 -> 10 -> 5 has gaps 1,2 repeated (no 00, no 1010)
x = 5; N = 30
bits, end = run(x, N, -1)
best, Mm = winners(end, N, -1)
path = [5]
for _ in range(N): path.append(T(path[-1], -1))
ok = all((Mm[N-i] == {path[i]}) if path[i] & 1 else (path[i] in Mm[N-i] <= {path[i], path[i]-1}) for i in range(N))
pairs = sum(Mm[N-i] == {path[i], path[i]-1} for i in range(N) if path[i] % 2 == 0)
print('3n-1 loop 5,7,10 over 30 steps: parity', ''.join(map(str, bits[:9])), '... W108 law (mirror form {x}, {x,x-1}) at all 30 dates:', ok,
      '; even dates with the pair {9,10}:', pairs, 'of', sum(p % 2 == 0 for p in path[:N]))
