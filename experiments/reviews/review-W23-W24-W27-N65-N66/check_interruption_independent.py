"""Independent referee checks of W23 section 1 (N65).
(1) numpy brute force over every odd start at larger scales than the author's test, both signs;
(2) dump all progressions (both signs, real parameters) for the C descent checker."""
import sys, time
import numpy as np
sys.path.insert(0, sys.argv[1])
from interrupted import forward, normalized

def brute(B, C, n, sign):
    x = np.arange(B | 1, 2 * C, 2, dtype=np.int64)
    seq = [x]
    for _ in range(n - 1):
        y = 3 * seq[-1] + sign
        while True:
            ev = (y % 2 == 0)
            if not ev.any():
                break
            y = np.where(ev, y // 2, y)
        seq.append(y)
    S = np.stack(seq)                       # n x N
    hits = set()
    for j in range(1, n - 1):
        low = np.delete(S, j, axis=0)
        lo = np.maximum(B, low.max(0) // 2 + 1)
        hi = np.minimum(np.minimum(C, low.min(0)), S[j] // 2)
        for i in np.nonzero(lo <= hi)[0]:
            hits.add((j, int(x[i]), int(S[-1, i])))
    return hits

def expand(gen):
    out = [(j, x + i * u, y + i * v) for j, x, y, u, v, c in gen for i in range(c)]
    assert len(out) == len(set(out))
    return set(out)

if __name__ == '__main__':
    mode = sys.argv[2]
    if mode == 'brute':
        for sign in (1, -1):
            for B, C, n in [(2**12, 2**12, 16), (3000, 9000, 14), (2**16, 2**17, 14), (10**6, 10**6 + 4000, 18),
                            (2**19, 3 * 2**18, 16), (2**19, 2**20, 20), (2**20, 2**21, 8), (2**20, 2**21, 10),
                            (10**6, 10**6, 9), (777777, 3 * 777777, 11)]:
                t = time.time()
                b = brute(B, C, n, sign)
                f = expand(forward(B, C, n, sign))
                g = expand(normalized(B, C, n, sign))
                print(f"sign {sign:+d} B={B} C={C} n={n}: brute {len(b)}, forward {len(f)}, centred {len(g)}, equal {b == f == g} ({time.time()-t:.1f}s)", flush=True)
                assert b == f == g
    else:
        sign = int(mode)
        with open(sys.argv[3], 'w') as fh:
            for cap, n in [(3781, 38), (44247, 41)]:
                groups = list(forward(2075 << 60, cap << 60, n, sign))
                tot = sum(g[5] for g in groups)
                print(f"sign {sign:+d} cap {cap} k={n}: {len(groups)} progressions, {tot} starts", flush=True)
                for j, x, y, u, v, c in groups:
                    fh.write(f"{cap} {y} {v} {c}\n")
