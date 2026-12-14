"""Independent closure of the reverse offset graph behind N136/N137.

State while reading the winning word backwards from the first meeting r:
  (d, z, zz, ones)  d = deficit, z = x - 3^d y, zz = number of leading zero
  bits of the word read so far (0..3), ones = True while the word read so far
  is 1^m (needed for the triple-zero exception).  Map (3x+e)/2, e = +1 or -1.
Backward step with preceding winning bit b and rival bit a:
  h = d + b - a,   prev z = (2z + e*3^d*b - e*a) / 3^a.
Rules (each justified in the report):
  0 <= h <= 2; integral; h > 0 => prev z not divisible by 3;
  no '100' in the winning word; '000' only as the exact prefix 000 1^m of the
  scanned word (anything else contains 000 1^j 01 or 0000 1); a 4th zero never.
The search tracks whether deficit 2 was reached ('hit').  It prints the full
reachable graph, the edges that lie on a route to a return (d = 0) that hit 2,
and every such route's structure.
"""
import sys
from collections import defaultdict, deque

ZCAP = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6

def build(e):
    start = (1, e, 0, True, False)          # state at r-1: x = 3y+e, b_{r-1} = 1 consumed
    seen = {start}; edges = defaultdict(list); q = deque([start]); ends = set()
    while q:
        s = q.popleft()
        d, z, zz, ones, hit = s
        if d == 0:
            ends.add(s); continue
        for b in (0, 1):
            if b == 1 and zz >= 2:           # 100
                continue
            if b == 0 and zz == 2 and not ones:   # 000 followed by a 0 somewhere later -> 000 1^j 01
                continue
            if b == 0 and zz == 3:           # 0000 1^m contains 00001
                continue
            for a in (0, 1):
                h = d + b - a
                if not 0 <= h <= 2: continue
                num = 2*z + e*3**d*b - e*a
                if num % 3**a: continue
                pz = num // 3**a
                if h > 0 and pz % 3 == 0: continue
                if abs(pz) > ZCAP: continue
                nzz = 0 if b else zz + 1
                # ones flag: the word read so far is 0^zz 1^m
                t = (h, pz, nzz, ones if b == 0 else (ones and zz == 0), hit or h == 2)
                edges[s].append(((b, a), t))
                if t not in seen:
                    seen.add(t); q.append(t)
    return start, seen, edges, ends

def useful(start, seen, edges, ends):
    good = {s for s in ends if s[4]}
    rev = defaultdict(list)
    for s, lst in edges.items():
        for lab, t in lst: rev[t].append((lab, s))
    co = set(good); q = deque(good)
    while q:
        t = q.popleft()
        for lab, s in rev[t]:
            if s not in co: co.add(s); q.append(s)
    return {s: [(lab, t) for lab, t in edges[s] if t in co] for s in co if s in edges}, good

def name(s):
    d, z = s[0], s[1]
    return {0: 'E', 1: 'A', 2: 'B'}[d] + '(%d)' % z

if __name__ == '__main__':
    for e in (1, -1):
        start, seen, edges, ends = build(e)
        u, good = useful(start, seen, edges, ends)
        unit = sorted({name(s) for s in ends if not s[4]})
        print('sign e=%+d, |z| cap %d: reachable states %d; returns without reaching 2: %s; '
              'returns after reaching 2: %d distinct offsets, smallest %s' % (
            e, ZCAP, len(seen), unit, len({s[1] for s in good}),
            sorted({s[1] for s in good}, key=abs)[:8]))
        # cut test: delete the two edges out of A(11) (after reading 01010 1^k 01 backwards);
        # then no return after reaching 2 may remain reachable from the start.
        cut = (1, 11*e)
        reach = {start}; q = deque([start])
        while q:
            s = q.popleft()
            if (s[0], s[1]) == cut and s[4]:
                continue
            for lab, t in edges.get(s, []):
                if t not in reach: reach.add(t); q.append(t)
        print('  cut at A(%d): hit returns still reachable = %d' % (11*e, sum(1 for s in reach if s[0] == 0 and s[4])))
        # the path from start to A(11): every useful state before the cut, in order of BFS
        pre = [s for s in reach if s in u and (s[0], s[1]) != cut]
        print('  useful states before the cut:', sorted({(name(s), s[2], s[4]) for s in pre}))
        # edges out of the first states, the ones N137 lists
        for s in sorted(u, key=lambda s: (s[4], abs(s[1]))):
            if abs(s[1]) <= 17 and not (s[4] and s[0] == 1 and abs(s[1]) in (8,)) :
                for (b, a), t in u[s]:
                    print('    %-7s zz=%d hit=%d  --b=%d,a=%d-->  %-7s hit=%d' % (name(s), s[2], s[4], b, a, name(t), t[4]))
