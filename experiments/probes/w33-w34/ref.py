"""Plain brute-force reference for probe.c (independent of the author's code).
Usage: python3 ref.py RULE K LO DOV   (prints the same lines as probe.c, without timings)"""
import sys

def mk(rule):
    a, c = {'p1': (3, 1), 'm1': (3, -1), 'p5': (5, 1)}[rule]
    return lambda x: (a * x + c) // 2 if x & 1 else x // 2

def main(rule, K, LO, DOV=1):
    T = mk(rule); B = 1 << K; N = max(K - 7, 1)
    lo = (1 << (K - 1)) if LO else 1
    kept = []; ys = []
    for x in range(lo, B):
        v = x; path = []
        for i in range(K):
            v = T(v)
            if v <= B: break
            path.append(v)
        else:
            kept.append(x)
            if v < 2 * B: ys.append(v)
    Y = sorted(set(ys))
    print(f"RULE {rule} K={K} kept_starts={len(kept)} first_band_y={len(ys)} distinct_first_band_y={len(Y)}")
    # W34
    if not DOV: kept = []
    U = {}; m1s = 0; occ = 0; occs = 0
    def g(u):
        v = u; mn = None
        for _ in range(K):
            v = T(v)
            if v <= u: return 0
            mn = v if mn is None else min(mn, v)
        return mn - u
    grp = {}
    for x in kept:
        p = [x]; v = x
        while True:
            v = T(v); p.append(v)
            if v <= B: break
        tau = len(p) - 1
        m1s += min(p[1:K + 1])
        for i in range(1, tau):
            gg = g(p[i])
            if gg > 0: occ += 1; occs += gg; U[p[i]] = gg
        for i in range(1, tau - K + 1):
            grp[(i - 1) // K] = grp.get((i - 1) // K, 0) + min(p[i:i + K])
    V = m1s + sum(U.values()); B2 = B * B
    if DOV: print(f"V K={K} sum_m1/B^2={m1s/B2:.6f} positive_occurrences={occ} distinct_contributors={len(U)} V={V} V/B^2={V/B2:.6f} every_occurrence_V/B^2={(m1s+occs)/B2:.6f} target=B^2/2 {'HOLDS' if 2*V <= B2 else 'FAILS'}")
    if DOV: print("  window-min group sums/B^2:", ' '.join(f"{grp[j]/B2:.4f}" for j in sorted(grp)[:12]))
    for h in (5, 6, 16):
        H = B << h; bins = {}; succ = ret = 0; atn = []; at2n = []
        for y in Y:
            v = y; t = 0
            while True:
                t += 1; v = T(v)
                if v <= B: ret += 1; break
                if v > H: succ += 1; bins[(t - 1) // N] = bins.get((t - 1) // N, 0) + 1; break
                if t == N: atn.append(v)
                if t == 2 * N: at2n.append(v)
        last = max(list(bins) + [3])
        print(f"W33 h={h} H=2^{K+h} n={N} starts={len(Y)} successes={succ} returns={ret}")
        print("  bins(width n):", ' '.join(str(bins.get(b, 0)) for b in range(last + 1)))
        m = (1 << N) - 1
        for tag, arr in (("t=n ", atn), ("t=2n", at2n)):
            print(f"  {tag} survivors={len(arr)} distinct_values={len(set(arr))} distinct_residues_mod_2^{N}={len({a & m for a in arr})}")

if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1)
