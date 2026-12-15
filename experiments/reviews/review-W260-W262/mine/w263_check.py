"""W263 gap-four replay, the W262 sharpness example under local record tests, and a small
'past and future together' search at gaps 2 and 4 (the next test W264 proposes)."""
import sys
from common import T, parents, path, first_from_below


def exact_first(z, y, cap, s=1):
    """Least k with some u<y, T^k u = z, pruning multiples of 3 above y (their ancestors are z*2^j)."""
    if z < y:
        return 0
    layer = {z}
    for k in range(1, cap+1):
        nxt = set()
        for w in layer:
            for p in parents(w, s):
                if p < y:
                    return k
                if p % 3 == 0:
                    continue
                nxt.add(p)
        layer = nxt
        if not layer:
            return None
    return None


def meet(x, y, d, cap=3000):
    X = path(x, d+cap)
    U = path(y, cap)
    for t in range(cap+1):
        if X[d+t] == U[t]:
            return t, X, U
    return None, X, U


def w263():
    x, y, d = 9371, 10011, 11
    X = path(x, d+4); U = path(y, 4)
    print('W263 states X_d..X_d+4:', X[d:], ' U:', U)
    print('  gaps at dates 0..4:', [X[d+i]-U[i] for i in range(5)])
    print('  y%3 =', y % 3, ' x<y<=T(x):', x < y <= T(x), ' all X[1..d+3] in (y,6y):', all(y < z < 6*y for z in X[1:d+4]))
    print('  exact first arrival from below y at X_d+i (i=0..3), cap d+i+3:',
          [exact_first(X[d+i], y, d+i+3) for i in range(4)], ' X_d+4 < y:', X[d+4] < y)
    print('  first arrival from below y at y itself (cap 40):', exact_first(y, y, 40))
    t, XX, UU = meet(x, y, d)
    print('  aligned meeting date of the two paths:', t)


def local_record(x, y, d, tcap=60, depthcap=60):
    """Finite N331 necessary conditions up to the meeting: x<y<=T(x), X_k>=y for 1<=k<=d+t,
    no u<y reaching T^s y in fewer than s+d steps (s=0..min(t,tcap))."""
    t, X, U = meet(x, y, d)
    ok = x < y <= T(x) and t is not None and all(z >= y for z in X[1:d+t+1])
    bad = None
    if ok:
        for s_ in range(0, min(t, tcap)+1):
            f = exact_first(U[s_], y, min(s_+d-1, depthcap))
            if f is not None and f < s_+d:
                bad = (s_, f); break
    return ok, t, bad


def search(N, dcap=30):
    out = {2: [], 4: []}
    cnt = {2: 0, 4: 0}
    for x in range(1, N+1, 2):
        X = path(x, dcap+1)
        Tx = X[1]
        for d in range(4, dcap+1):
            V = X[d]
            for g in (2, 4):
                for sg in (g, -g):
                    w = 2*(T(V)+sg) - 1
                    if w % 3: continue
                    y = w//3
                    if y % 2 == 0 or not (x < y <= Tx) or y < 21: continue
                    if not all(z >= y for z in X[1:d+1]): continue
                    # backward test at date 0: no u<y reaches y or V in fewer than d steps
                    if exact_first(y, y, d-1) is not None or exact_first(V, y, d-1) is not None:
                        continue
                    cnt[g] += 1
                    t, XX, UU = meet(x, y, d, cap=400)
                    # forward survival: dates after d on which X stays >= y (every explicit orbit drops eventually)
                    fwd = next(k for k in range(1, 10**6) if XX[d+k] < y) if t is None or True else None
                    hi = max(X[d-j] for j in range(6))
                    out[g].append((x, y, d, t, fwd, round(hi/y, 3)))
    return cnt, out


if __name__ == '__main__':
    w263()
    print('W262 equality example x=1215,y=1297,d=11 local record test (ok, meet, first violation):',
          local_record(1215, 1297, 11))
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    cnt, out = search(N)
    for g in (2, 4):
        fw = sorted(out[g], key=lambda e: -e[4])
        print('gap %d, odd x<=%d, d<=30: pass backward test at date 0 (and x<y<=Tx, X_1..X_d>=y): %d'
              % (g, N, cnt[g]))
        print('   longest forward survival (dates after d with X>=y) (x,y,d,meet,fwd,max_{j<=5}/y):', fw[:6])
        from collections import Counter
        print('   survival histogram:', sorted(Counter(e[4] for e in out[g]).items())[:20])
        if g == 2:
            print('   min max_{j<=5}/y over backward survivors:', min(e[5] for e in out[g]) if out[g] else None)
