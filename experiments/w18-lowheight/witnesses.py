"""Integer witnesses: many distinct integers near B whose exact orbits look like low cycle windows.
Part 1 (rigorous): count words (a_1..a_n) with 0 < j*log2(3) - S_j < H-1-eta for all j<=n.
Every odd x in [B,2B) realizing such a word has its next n odd iterates in [B, 2^H B).
Words fix x mod 2^(S_n+1); distinct words give disjoint sets; so the count is
>= sum_words floor(B / 2^(S_n+1)) (we use floor(B/2^(S+2)) to count odd-only classes conservatively:
a class mod 2^(S+1) of odd numbers has >= floor(B/2^(S+1)) members in [B,2B)).
Part 2 (sampled): fraction of uniform odd x in [B,2B) whose orbit stays >= B for n odd steps,
and of those, whose window mean of B/x exceeds 2075/A = 0.0469 (the needed cycle mean).
"""
import random, sys
from collections import defaultdict
UNIT = 2**60
B = 2075*UNIT
Q = 137528045312
ETA = 2**20  # margin: require 3^j * 2^20 < 2^(S+H-1) * (2^20-1)

def rigorous(n, H):
    # state: S_j ; condition per j on S_j only
    cnt = {0: 1}
    for j in range(1, n+1):
        p3 = 3**j
        nxt = defaultdict(int)
        for S, c in cnt.items():
            a = 1
            while True:
                S2 = S + a
                if not (p3 > 2**S2):
                    break  # larger a only lowers height further
                if p3*ETA < 2**(S2+H-1)*(ETA-1):
                    nxt[S2] += c
                a += 1
        cnt = nxt
    words = sum(cnt.values())
    ints = sum(c*(B // 2**(S+1)) for S, c in cnt.items())
    return words, ints

def sample(N, nmax, seed=1):
    rng = random.Random(seed)
    thr_num, thr_den = 469, 10000   # 0.0469
    surv = [0]*(nmax+1); heavy = [0]*(nmax+1)
    for _ in range(N):
        x = B + 2*rng.randrange(B//2) + 1
        acc = 0.0
        for j in range(1, nmax+1):
            acc += B/x
            x = 3*x + 1
            x //= x & -x
            if x < B:
                break
            surv[j] += 1
            if acc/j > 0.0469:
                heavy[j] += 1
    return surv, heavy

if __name__ == '__main__':
    print('part1: n H words ints(lower bound) ints/Q')
    for H in (2, 3, 4):
        for n in (10, 20, 30, 35, 40, 44):
            w, i = rigorous(n, H)
            print(n, H, w, i, f"{i/Q:.3e}", flush=True)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    nmax = 600
    surv, heavy = sample(N, nmax)
    print('part2: N', N, '; n surv_frac heavy_frac est_count_heavy est/Q')
    for n in (10, 20, 44, 60, 80, 100, 150, 200, 250, 300, 400, 500, 600):
        sf, hf = surv[n]/N, heavy[n]/N
        print(n, f"{sf:.3e}", f"{hf:.3e}", f"{hf*B/2:.3e}", f"{hf*B/2/Q:.3e}", flush=True)
