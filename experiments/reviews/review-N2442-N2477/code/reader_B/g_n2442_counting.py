"""Audit N2477's input from N2442 section 1: exact small-box check of the two counting facts on which the
'record estimate' rests (they are what makes the exceptional proportion small):
  (i)  at a record date i (H_i = max_{j<=i} H_j, H_i <= Y) with odd count k:  H x_i - i H/3 <= x <= H x_i,
       hence x_i < 2^R + i/3 and at most 1 + iH/3 starts share (i, k, x_i);
  (ii) per class (i,k) the number of starts failing the next-n-parities test is at most
       (3+4b) * (1+iH/3) * #{failing residues mod 2^n}.
Exact integer arithmetic for (i); the test threshold uses floats well away from ties."""
import math
from collections import Counter, defaultdict
alpha = math.log2(3)
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def failing_residues(n, thr):
    """number of residues mod 2^n whose first n parities violate |#odd in first l - l/2| <= thr for some 1<=l<=n"""
    cnt = 0
    for r in range(1 << n):
        y = r; qq = 0; bad = False
        for l in range(1, n + 1):
            qq += y & 1; y = T(y)
            if abs(qq - l / 2) > thr: bad = True; break
        cnt += bad
    return cnt

for b in (10, 12, 14):
    Y = 1 << b
    for u in (0.25, 1.0, 2.0):
        mult = Counter(); cls = Counter(); fail = Counter(); failing_starts = set()
        maxratio = 0.0
        for x in range(1, Y):
            y = x; q = 0; hmax = 0.0
            for i in range(0, 12 * b + 1):
                h = i - alpha * q
                if h >= hmax - 1e-12:
                    hmax = max(hmax, h)
                    if h <= b + 1e-12:                           # record with H_i <= Y
                        # exact interval claim: 0 <= 2^i z - 3^k x <= (i/3) 2^i
                        off = (y << i) - 3 ** q * x
                        assert 0 <= 3 * off <= i << i, (x, i)
                        R = b - h; n = math.floor(R + 1e-12)
                        assert y < 2 ** R + i / 3 + 1e-9
                        mult[i, q, y] += 1; cls[i, q] += 1
                        thr = math.sqrt(u * R)
                        w = y; qq = 0
                        for l in range(1, n + 1):
                            qq += w & 1; w = T(w)
                            if abs(qq - l / 2) > thr:
                                fail[i, q] += 1; failing_starts.add(x); break
                q += y & 1; y = T(y)
        for (i, q, z), m in mult.items():
            H = 2.0 ** (i - alpha * q)
            assert m <= 1 + i * H / 3 + 1e-9, (i, q, z, m)
            maxratio = max(maxratio, m / (1 + i * H / 3))
        cache = {}
        worst = 0.0; total_bound = 0.0
        for (i, q), f in fail.items():
            h = i - alpha * q; R = b - h; n = math.floor(R + 1e-12); H = 2.0 ** h
            key = (n, round(math.sqrt(u * R), 9))
            if key not in cache: cache[key] = failing_residues(n, math.sqrt(u * R))
            bound = (3 + 4 * b) * (1 + i * H / 3) * cache[key]
            assert f <= bound + 1e-9, (i, q, f, bound)
            worst = max(worst, f / bound); total_bound += bound
        print(f"b={b} u={u}: record classes {len(cls)}, triples {len(mult)}; max multiplicity/(1+iH/3) = {maxratio:.3f} (<=1); "
              f"classes with failures {len(fail)}, failing starts {len(failing_starts)} of {Y-1}; "
              f"max per-class failures/bound = {worst:.4f} (<=1)")
print("counting facts (i),(ii) hold exactly on these boxes")
