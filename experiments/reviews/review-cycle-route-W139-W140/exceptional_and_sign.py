#!/usr/bin/env python3
"""Identity (3)/(2), exceptional lengths, and the 3n-1 sign test for W139/W140.

sign = +1: Collatz T(x) = (3x+1)/2 (odd), x/2 (even).  sign = -1: mirror (3x-1)/2.
Identity: x + sign * sum_i (R_{s_i} - R_{e_i}) = R_L T^L(x), R_j = 2^j / 3^{A_j}.
Exceptional length (W139 sec. 1, W140 sec. 1): some 1 <= x <= 2^{L/2} has an L-step parity
word with at most r maximal runs of odd inputs.
For a parity word w the starting residue is x = -sign * sum_i (R_{s_i} - R_{e_i}) mod 2^L
(2-adically), unique mod 2^L; its least positive representative decides.
"""
from fractions import Fraction as F
from itertools import combinations
import random, math, sys

def T(x, sign):
    return x // 2 if x % 2 == 0 else (3 * x + sign) // 2

def word_of(x, L, sign):
    w = []
    for _ in range(L):
        w.append(x % 2); x = T(x, sign)
    return w, x

def runs_of(w):
    runs = []; j = 0; L = len(w)
    while j < L:
        if w[j] == 1:
            s = j
            while j < L and w[j] == 1:
                j += 1
            runs.append((s, j))
        else:
            j += 1
    return runs

def R(j, A):
    return F(2**j, 3**A)

def identity_check(n=4000, seed=7):
    rng = random.Random(seed); bad = 0
    for sign in (1, -1):
        for _ in range(n):
            L = rng.randint(1, 60); x = rng.randint(1, 2**40)
            w, xL = word_of(x, L, sign)
            A = [0]
            for b in w: A.append(A[-1] + b)
            lhs = F(x) + sign * sum(R(s, A[s]) - R(e, A[e]) for s, e in runs_of(w))
            if lhs != R(L, A[L]) * xL:
                bad += 1
    return bad

def residue(L, runs, sign):
    """x mod 2^L for a word given by its odd runs (s,e) with e<=L."""
    mod = 1 << L
    inv3 = pow(3, -1, mod)
    tot = 0; A = 0; prev = 0
    # A_j at run starts/ends
    for s, e in runs:
        As = A; Ae = A + (e - s); A = Ae
        tot += (pow(2, s, mod) * pow(inv3, As, mod) - pow(2, e, mod) * pow(inv3, Ae, mod))
    return (-sign * tot) % mod

def exceptional(Lmax, r, sign):
    """set of L <= Lmax that are exceptional (min positive starting x <= 2^{L/2}) and the witnesses"""
    exc = {}
    for L in range(1, Lmax + 1):
        best = None
        cut = math.isqrt(1 << L)  # floor(2^{L/2})
        # words with k runs, 0<=k<=r: choose 2k cut points s1<e1<s2<...; runs are [s,e) with e<=L,
        # and consecutive runs must be separated (e_i < s_{i+1}).
        for k in range(0, r + 1):
            for pts in combinations(range(L + 1), 2 * k):
                runs = [(pts[2*i], pts[2*i+1]) for i in range(k)]
                if any(runs[i][1] >= runs[i+1][0] for i in range(k - 1)):
                    continue
                x = residue(L, runs, sign) or (1 << L)
                if x <= cut and (best is None or x < best[0]):
                    best = (x, runs)
        if best is not None:
            exc[L] = best
    return exc

def early_form_values(n=3000, seed=11):
    """W140 sec. 2 common form / W139 sec. 3 projection: x + sign*(signed endpoint terms before a cut).
    Evaluate at every cut position (initial segment of the ordered endpoint list) on real rows."""
    rng = random.Random(seed); out = {}
    for sign in (1, -1):
        mn = None
        for _ in range(n):
            L = rng.randint(4, 40); x = rng.randint(1, 2**12)
            w, _ = word_of(x, L, sign)
            A = [0]
            for b in w: A.append(A[-1] + b)
            ends = []
            for s, e in runs_of(w):
                ends += [(+1, s), (-1, e)]
            for c in range(len(ends) + 1):
                v = F(x) + sign * sum(sg * R(j, A[j]) for sg, j in ends[:c])
                mn = v if mn is None or v < mn else mn
        out[sign] = mn
    # the mirror witness: x = 1 is odd forever under 3x-1; one run [0, L); early part = x - R_0 = 0
    L = 30; w, _ = word_of(1, L, -1); A = [0]
    for b in w: A.append(A[-1] + b)
    mirror_zero = F(1) - (R(0, 0))
    collatz_neg = F(-1) + (R(0, 0))   # Collatz at x = -1: (3(-1)+1)/2 = -1, odd forever
    return out, mirror_zero, collatz_neg

if __name__ == "__main__":
    print("identity (3) mismatches over 8000 random words, both signs:", identity_check())
    for r, Lmax in ((1, 64), (2, 48), (3, 26)):
        for sign in (1, -1):
            exc = exceptional(Lmax, r, sign)
            Ls = sorted(exc)
            tag = "3n+1" if sign == 1 else "3n-1"
            big = max(Ls) if Ls else None
            print(f"{tag} r={r}: exceptional L <= {Lmax}: count {len(Ls)}, largest {big}; "
                  f"first few {[(L, exc[L][0]) for L in Ls[:6]]}; last {[(L, exc[L][0]) for L in Ls[-3:]]}")
    vals, mz, cn = early_form_values()
    print(f"min over real rows and cuts of the early form: 3n+1 -> {vals[1]} (must be > 0); 3n-1 -> {vals[-1]}")
    print(f"mirror x=1 (odd forever under 3n-1): early form x - R_0 = {mz}; Collatz x=-1: x + R_0 = {cn}")
