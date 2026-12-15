"""Independent checks of W180 (v1): the coefficient inequality (1) exhaustively on short words,
rank of the overlapping matrices on the record-minimum words, and whether the late-window hypothesis
(survive n = floor(log_{8/3} Z) rounds) is ever met in the computed range."""
import math, sys, json
from itertools import product
from fractions import Fraction as Q

def least_start_res(bits):
    n = len(bits); D = 8**n
    R = (-sum(b * 8**i * pow(9, -(i+1), D) for i, b in enumerate(bits))) % D
    return R if R else D

def path(Z, bits):
    zs = [Z]
    for b in bits:
        assert (9*zs[-1] + b) % 8 == 0; zs.append((9*zs[-1] + b)//8)
    return zs

# ---- (1): P(E)b_i = 0 for 0<=i<n-m  ==>  B 9^m >= min(8^n/(Z+1), Z (9/8)^n)
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
K = {1: 6, 2: 5, 3: 4, 4: 3, 5: 2, 6: 2}
cands = {}
for m, k in K.items():
    C = sorted((c for c in product(range(-k, k+1), repeat=m+1) if any(c)), key=lambda c: sum(map(abs, c)))
    Bs = [sum(map(abs, c)) for c in C]
    # mask[p] = bitset of candidates (sorted by B) annihilating the binary row with integer code p
    mask = {}
    for p in range(2**(m+1)):
        row = [(p >> (m - j)) & 1 for j in range(m+1)]
        x = 0
        for idx_, c in enumerate(C):
            if sum(ci*ri for ci, ri in zip(c, row)) == 0: x |= 1 << idx_
        mask[p] = x
    cands[m] = (C, Bs, mask)
tests = viol = 0; tight = None; nonzero_found = 0
for n in range(2, NMAX+1):
    for bits in product((0, 1), repeat=n):
        Z = least_start_res(bits); path(Z, bits)
        for m in range(1, min(n-1, max(K)) + 1):
            C, Bs, mask = cands[m]
            rows = {int(''.join(map(str, bits[i:i+m+1])), 2) for i in range(n-m)}
            ok = -1
            for p in rows: ok &= mask[p]
            if ok == 0: continue
            B = Bs[(ok & -ok).bit_length() - 1]; tests += bin(ok).count('1'); nonzero_found += 1
            # B*9^m >= min(8^n/(Z+1), Z*9^n/8^n), exactly
            lhs = Q(B * 9**m); rhs = min(Q(8**n, Z+1), Q(Z * 9**n, 8**n))
            if lhs < rhs: viol += 1
            ratio = lhs / rhs
            if tight is None or ratio < tight[0]: tight = (ratio, n, ''.join(map(str, bits)), m, B, Z)
print('inequality (1): words n<=%d, (word,m) pairs with a small annihilator: %d, annihilators tested: %d, violations: %d'
      % (NMAX, nonzero_found, tests, viol))
print('tightest case: lhs/rhs = %.4f at n=%d word=%s m=%d B=%d Z=%d' % (float(tight[0]), *tight[1:]))

# ---- rank of H_m on the record-minimum words (from own_mn.py output)
mins = json.load(open('mn.json'))
def H(bits, m): return [list(bits[i:i+m+1]) for i in range(len(bits)-m)]
def rank(A):
    A = [[Q(x) for x in row] for row in A]; rk = 0; cols = len(A[0]) if A else 0
    for c in range(cols):
        piv = next((i for i in range(rk, len(A)) if A[i][c] != 0), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]
        for i in range(len(A)):
            if i != rk and A[i][c] != 0:
                f = A[i][c] / A[rk][c]; A[i] = [a - f*b for a, b in zip(A[i], A[rk])]
        rk += 1
    return rk
print('n  Z=M_n  L=min(log9(8^n/(Z+1)),log9(Z r^n))  floorL  rank H_floorL / cols   m=n//2: rank / cols')
for n in (10, 20, 30, 40, 41, 42):
    Z, w = mins[str(n)]; bits = [int(c) for c in w]; path(Z, bits)
    L = min(math.log(8**n/(Z+1), 9), math.log(Z*(9/8)**n, 9)); fl = math.floor(L); m = n//2
    print(n, Z, round(L, 3), fl, rank(H(bits, fl)), fl+1, '  ', rank(H(bits, m)), m+1)

# ---- is the late-window hypothesis ever met?  need a start Z surviving n >= floor(log_{8/3} Z) rounds
print('M_n vs (8/3)^(n+1): first n where M_n < (8/3)^(n+1) (needed for a late window to exist below M_n):',
      [n for n in range(1, 43) if mins[str(n)][0] < (8/3)**(n+1)])
print('log_{8/3}(M_42) = %.2f rounds would be needed; M_42 survives 42' % math.log(mins['42'][0], 8/3))
