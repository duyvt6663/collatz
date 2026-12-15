#!/usr/bin/env python3
"""Independent check of W138 eq. (1): a parity segment of length L with at most r odd runs
forces log2 x >= L - o_r(L).  Every parity word of length L fixes x mod 2^L; the smallest
positive start is that residue (2^L if 0).  We enumerate ALL words with <= r odd runs and
report the worst deficit L - log2(x_min), for 3n+1 and for the 3n-1 mirror.
Residue formula (W138 eq. 2): x + s*sum_runs (R_s - R_e) = R_L x_L, R_j = 2^j / 3^{A_j},
s = +1 for 3n+1, s = -1 for 3n-1, so x = -s*sum (R_s - R_e) mod 2^L.  Checked by simulation."""
import itertools, math, random, sys

def T(x, sign):
    return x // 2 if x % 2 == 0 else (3 * x + sign) // 2

def word_of(x, L, sign):
    w = []
    for _ in range(L):
        w.append(x & 1); x = T(x, sign)
    return w

def residue(runs, L, sign):
    M = 1 << L
    inv3 = pow(3, -1, M)
    tot, A = 0, 0
    for s, e in runs:
        Rs = (pow(2, s, M) * pow(inv3, A, M)) % M
        A2 = A + (e - s)
        Re = (pow(2, e, M) * pow(inv3, A2, M)) % M if e < L else 0
        tot += Rs - Re
        A = A2
    x = (-sign * tot) % M
    return x if x else M

def runs_iter(L, r):
    # boundaries 0<=s1<e1<s2<e2<...<=L, runs [s,e) maximal (e_i < s_{i+1})
    for k in range(0, r + 1):
        for b in itertools.combinations(range(L + 1), 2 * k):
            runs = [(b[2*i], b[2*i+1]) for i in range(k)]
            yield runs

def worst(L, r, sign):
    best = (-1, None, None)
    for runs in runs_iter(L, r):
        x = residue(runs, L, sign)
        d = L - math.log2(x)
        if d > best[0]:
            best = (d, runs, x)
    return best

if __name__ == '__main__':
    random.seed(1)
    # self-test of the residue formula against direct simulation
    for sign in (1, -1):
        for _ in range(3000):
            L = random.randint(1, 40); k = random.randint(0, 4)
            b = sorted(random.sample(range(L + 1), min(2 * k, L + 1) // 2 * 2))
            runs = [(b[2*i], b[2*i+1]) for i in range(len(b) // 2)]
            x = residue(runs, L, sign)
            w = [0] * L
            for s, e in runs:
                for j in range(s, e): w[j] = 1
            assert word_of(x, L, sign) == w, (sign, L, runs, x)
    print('residue formula agrees with simulation on 6000 random words')
    plan = {1: [8, 16, 32, 64, 128, 256], 2: [8, 16, 24, 32, 48, 64], 3: [8, 12, 16, 20, 24, 30]}
    for r, Ls in plan.items():
        for L in Ls:
            out = []
            for sign, name in ((1, '3n+1'), (-1, '3n-1')):
                d, runs, x = worst(L, r, sign)
                out.append(f"{name}: worst deficit {d:6.2f} ({d/L:5.3f} L) runs={runs} x={x}")
            print(f"r={r} L={L:4d} | " + ' | '.join(out))
            sys.stdout.flush()
