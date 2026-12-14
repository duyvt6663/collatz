"""Referee check of the N134 examples with an independent method (memoized
maximum odd count, as in W98's short_control) rather than layered inverse trees."""
from functools import lru_cache
def T(x): return (3*x+1)//2 if x % 2 else x//2
@lru_cache(None)
def best(x, n):                       # max odd count over n-step paths ending at x
    if n == 0: return 0
    m = best(2*x, n-1)
    if x % 3 == 2: m = max(m, 1 + best((2*x-1)//3, n-1))
    return m
def deficits(x, N):
    p = [x]
    for _ in range(N): p.append(T(p[-1]))
    X = p[-1]
    a = [sum(q % 2 for q in p[i:N]) for i in range(N+1)]
    return X, [best(X, N-i) - a[i] for i in range(N+1)]
for (x, N) in [(36,5),(37,5),(38,5),(516,9),(523,9),(24,4),(26,4)]:
    print(x, N, deficits(x, N))
# winners at depth 5 for X=11 and depth 9 for X=83
def starts(X, n):
    S = {X}
    for _ in range(n):
        S = {w for v in S for w in [2*v] + ([(2*v-1)//3] if v % 3 == 2 else [])}
    return S
for X, n in [(11,5),(83,9)]:
    W = sorted(x for x in starts(X, n) if deficits(x, n)[1][0] == 0)
    print('X', X, 'depth', n, 'initial winners', W,
          'max deficits', [max(deficits(x, n)[1]) for x in W])
