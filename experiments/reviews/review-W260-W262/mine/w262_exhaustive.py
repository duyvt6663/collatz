"""Independent exhaustive check of the W262 dichotomy, for 3n+1 and (mirrored) 3n-1.

Forward search: every start x<=N, every date d>=4 on its path, every odd y>x, y>=21,
with |T(T^d x) - T(y)| = 2. Checks:
  (A) V = T^d x equals 3y+5s (never 3y-3s);
  (B) alt1 (some positive v<y reaches y or V in <=3 steps) or
      alt2 (max_{0<=j<=min(5,d)} T^{d-j}x >= (32y+46s)/3);
and records the cases with equality in alt2 (sharpness), and the 'record-like' subset
x<y<=T(x), T^k x>=y for 1<=k<=d (N331 necessary conditions).
Also a direct residue proof check: for every odd y in a range, enumerate ALL backward paths
of length 5 from V and confirm each meets a value >= bound or a dead end (multiple of 3 above y)
or alt1 holds.
"""
import sys
from collections import Counter
from common import T, parents, path, first_from_below


def alt1(y, V, s):
    a = first_from_below(y, y, 3, s)
    b = first_from_below(V, y, 3, s)
    return (a is not None) or (b is not None)


def forward(N, s, cap):
    st = Counter()
    sharp = []
    minratio = None
    for x in range(1, N+1):
        v = [x]
        seen = {x}
        while len(v) <= cap:
            nx = T(v[-1], s)
            v.append(nx)
            if nx in seen and len(v) > 3*len(seen):
                break
            seen.add(nx)
        for d in range(4, len(v)):
            V = v[d]
            TV = T(V, s)
            for g in (2, -2):
                w = 2*(TV+g) - s
                if w % 3:
                    continue
                y = w//3
                if y % 2 == 0 or y <= x or y < 21:
                    continue
                assert abs(TV - T(y, s)) == 2
                st['pairs'] += 1
                assert V == 3*y + 5*s, (x, d, y, V)
                a1 = alt1(y, V, s)
                hi = max(v[d-j] for j in range(0, min(5, d)+1))
                a2 = 3*hi >= 32*y + 46*s
                assert a1 or a2, ('COUNTEREXAMPLE', s, x, d, y)
                st['alt1'] += a1
                st['alt2'] += a2
                st['alt2 only'] += (a2 and not a1)
                if not a1:
                    if minratio is None or hi*minratio[1] < minratio[0]*y:
                        minratio = (hi, y, x, d)
                    if 3*hi == 32*y + 46*s:
                        st['alt1 fails, alt2 with equality'] += 1
                        reclike = (y <= T(x, s) and all(v[k] >= y for k in range(1, d+1)))
                        st['  ... of which record-like'] += reclike
                        if len(sharp) < 6:
                            sharp.append((x, d, y, y % 9, reclike, v[max(0, d-6):d+1]))
                    if y <= T(x, s) and all(v[k] >= y for k in range(1, d+1)):
                        st['alt1 fails and record-like'] += 1
    return st, minratio, sharp


def backward(Y, s):
    st = Counter()
    for y in range(21, Y+1, 2):
        V = 3*y + 5*s
        if alt1(y, V, s):
            st['alt1'] += 1
            continue
        st['alt1 fails'] += 1
        # all backward paths of length <=5 from V avoiding values >= bound and dead ends
        paths = [(V,)]
        for _ in range(5):
            nxt = []
            for p in paths:
                for q in parents(p[-1], s):
                    if 3*q >= 32*y + 46*s:
                        continue
                    if q % 3 == 0 and q > y:
                        continue   # every ancestor is q*2^k > y: x<y impossible
                    assert q >= y, ('low ancestor without big value', s, y, p, q)
                    nxt.append(p + (q,))
            paths = nxt
        assert not paths, ('surviving path', s, y, paths[:2])
        st['residue ' + str(y % 9)] += 1
        # the 3y-3s branch: V'=3y-3s multiple of 3 -> only doublings
        assert (3*y - 3*s) % 3 == 0
    return st


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    for s in (1, -1):
        print('sign', '+1' if s == 1 else '-1')
        print('  backward, odd 21<=y<=200001:', dict(backward(200001, s)))
        st, mr, sharp = forward(N, s, 2000)
        print('  forward x<=%d:' % N, dict(st))
        print('  least max_{j<=5}/y when alt1 fails: %s/%s = %.6f  (x=%d, d=%d); 32/3=%.6f' % (mr[0], mr[1], mr[0]/mr[1], mr[2], mr[3], 32/3))
        for e in sharp:
            print('  equality case x,d,y,y%9,record-like,last states:', e)
