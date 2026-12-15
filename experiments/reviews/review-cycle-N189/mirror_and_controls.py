#!/usr/bin/env python3
"""Sign-blindness and scope controls for W138 (N190), the cycle candidate log P = o(m).
1. Positive cycles of the 3n-1 mirror (shortcut map): P, K, m.
2. W138 identity (2) and its 'early projection' on mirror and Collatz examples: where the sign enters.
3. 3x+d control with d = 2^P - 3^K: 1-cycles (m = 1) of every length P, with x_min = 3^K - 2^K.
   Shows the x_min <= poly(P) input (Simons-de Weger Cor. 13) is load-bearing and that the
   theorem cannot be uniform in d.
4. Size of the Simons-de Weger Cor. 13 bound h_min = log2(x_min+1) as a function of P."""
from fractions import Fraction as Fr
import math

def T(x, s): return x // 2 if x % 2 == 0 else (3 * x + s) // 2

def cycles(s, N=200000):
    seen = {}
    found = set()
    for x0 in range(1, N):
        x, path = x0, []
        while x not in seen and x > 0 and len(path) < 10000:
            seen[x] = x0; path.append(x); x = T(x, s)
            if x in path:
                i = path.index(x); cyc = path[i:]; found.add(min(cyc)); break
    out = []
    for mn in sorted(found):
        cyc = [mn]; x = T(mn, s)
        while x != mn: cyc.append(x); x = T(x, s)
        par = [c & 1 for c in cyc]
        P, K = len(par), sum(par)
        # m = number of maximal odd runs around the circle (= odd x with 4 | 3x+s, Brox descents)
        m = sum(1 for i in range(P) if par[i] == 1 and par[(i + 1) % P] == 0)
        out.append((mn, P, K, m, cyc))
    return out

print('== 1. positive cycles (starts < 2*10^5)')
for s, name in ((1, '3n+1'), (-1, '3n-1')):
    for mn, P, K, m, cyc in cycles(s):
        print(f'{name}: min {mn:3d}  P={P:2d} K={K:2d} m={m}  log P={math.log(P):.3f}  cycle={cyc}')

print('== 2. identity x + s*sum_runs(R_s - R_e) = R_L x_L and the early projection')
def runs_of(x, L, s):
    par = []; y = x
    for _ in range(L): par.append(y & 1); y = T(y, s)
    runs, j = [], 0
    while j < L:
        if par[j]:
            e = j
            while e < L and par[e]: e += 1
            runs.append((j, e)); j = e
        else: j += 1
    return runs, y
def R(j, A): return Fr(2**j, 3**A)
for s, name, x, L in ((1, '3n+1', 27, 60), (-1, '3n-1', 1, 60), (-1, '3n-1', 2**10, 60), (1, '3n+1 at x=-1', -1, 60)):
    runs, xL = runs_of(x, L, s)
    A = 0; lhs = Fr(x); early = Fr(x); terms = []
    for (a, e) in runs:
        Rs, Re = R(a, A), R(e, A + e - a); A += e - a
        lhs += s * (Rs - Re)
        # early = dates < L/2 here as an illustration of the projection (late = within o(L) of L)
        if a < 0.9 * L: early += s * Rs
        if e < 0.9 * L: early -= s * Re
    rhs = R(L, A) * xL
    print(f'{name:14s} x={x:6d} L={L}: identity holds={lhs == rhs}; runs={len(runs)}; '
          f'early projection = {float(early):.6g} (must be >0 for the W138 contradiction)')

print('== 3. 3x+d control, d = 2^P - 3^K > 0: a 1-cycle with x_min = 3^K - 2^K')
for P in (5, 8, 13, 16, 21, 27, 46, 65):
    K = int(P / math.log2(3))
    d = 2**P - 3**K
    x = 3**K - 2**K
    if d <= 0 or d % 2 == 0 or d % 3 == 0:
        continue
    y, par = x, []
    for _ in range(P): par.append(y & 1); y = T(y, d)
    m = sum(1 for i in range(P) if par[i] == 1 and par[(i + 1) % P] == 0)
    print(f'P={P:3d} K={K:3d} d={d}  cycle back to x: {y == x}  m={m}  log2 x_min={math.log2(x):.1f}  (vs log2 P={math.log2(P):.1f})')

print('== 4. Simons-de Weger Cor. 13: x_min < m*exp(13.3*(0.46057+ln K)); h_min bound in bits')
for P in (10**3, 10**6, 10**12, 10**18, 10**24):
    K = P  # K <= P, m <= P: crude
    h = math.log2(P) + 13.3 * (0.46057 + math.log(K)) / math.log(2)
    print(f'P={P:.0e}: h_min < {h:.1f} bits = {h/math.log2(P):.2f} * log2 P')
