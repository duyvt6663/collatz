"""Check W256 and W259 with integer and rational arithmetic, Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def path(x, n):
    v = [x]
    for _ in range(n):
        v.append(T(v[-1]))
    return v


def counts(v):
    r = [0]
    for a in v[:-1]:
        r.append(r[-1]+a%2)
    return r


def meeting(X, U):
    t = len(X)-1
    assert len(U) == t+1 and X[t] == U[t]
    assert all(X[i] != U[i] for i in range(t))
    A, B = counts(X), counts(U)
    g = [(B[t]-B[i])-(A[t]-A[i]) for i in range(t+1)]
    assert g[-1] == 0
    out = []
    next_diff = t
    for i in reversed(range(t)):
        x, u = X[i], U[i]
        if (x-u)%2:
            next_diff = i
        l = next_diff-i
        assert next_diff < t
        z = F((x-u) << i, 3**A[i])
        assert (abs(z.numerator) & -abs(z.numerator)) == 1 << next_diff
        assert z == F(x << i, 3**A[i])-F(3)**(B[i]-A[i])*F(u << i, 3**B[i])
        if l and (i == 0 or (X[i-1]-U[i-1])%2):
            out.append((i, l, g[i]))
        if g[i] != 0:
            continue
        stat['balanced dates'] += 1
        if l:
            stat['balanced matches'] += 1
            stat['X lower' if x < u else 'U lower'] += 1
        H, L = (X, U) if x > u else (U, X)
        # Recompute the odd counts by scanning suffixes for the actual orientation.
        J = []
        product = F(1)
        for j in range(i, t):
            a, c = H[j], L[j]
            if a%2:
                product *= F(3*a+1, 3*a)
            if c%2:
                if a%2 == 0 or (a > c and counts(H[j:])[-1] != counts(L[j:])[-1]):
                    J.append(j)
        assert J and min(J) >= next_diff
        upper = product * sum(F(1, 3*L[j]) for j in J)
        assert F(2**l, H[i]) <= F(H[i]-L[i], H[i]) <= upper
        if l and (best[0] < l or (best[0] == l and len(J) < best[1])):
            best[:] = [l, len(J), H[i], L[i], t-i, [j-i for j in J]]
    return out[::-1]


if __name__ == '__main__':
    stat, best = Counter(), [0, 0]
    for x, y, d, t in (
        (45888236199, 51624265727, 3, 34),
        (223162778500342097070304221330327463, 238309080361449299947634439477258879, 11, 107),
    ):
        X, U = path(x, d+t)[d:], path(y, t)
        runs = meeting(X, U)
        print('lag, meeting, runs, sum, max, balanced runs', d, t, len(runs),
              sum(l for i,l,g in runs), max(l for i,l,g in runs),
              [(i,l) for i,l,g in runs if g == 0])
    stat.clear()
    best[:] = [0, 0]
    paths = [path(x, 16) for x in range(1,2049)]
    for t in range(1,17):
        groups = defaultdict(list)
        for v in paths:
            if len(set(v[:t+1])) == t+1:
                groups[v[t]].append(v[:t+1])
        for group in groups.values():
            for X, U in combinations(group, 2):
                if X[-2] == U[-2]:
                    continue
                stat['pairs'] += 1
                stat['dates'] += t
                runs = meeting(X, U)
                stat['runs'] += len(runs)
                stat['no match'] += int(not runs)
                stat['multiple labels'] += int(len({g for _,_,g in runs}) > 1)
                stat['in 8-band'] += int(max(X+U) <= 8*min(X+U))
    print(dict(stat))
    print('longest balanced example', best)
