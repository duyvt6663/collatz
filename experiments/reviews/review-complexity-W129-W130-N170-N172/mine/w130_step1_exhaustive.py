"""Exhaustive exact test of W130 Step 1 (symmetric-square propagation) for small orders.

For r = 1..5 and every parity prefix b_0..b_{n-1} (so c_0..c_n, c_{i+1} = c_i or c_i/3), compute
the full space of order-r rules p (sum_j p_j c_{i+j} = 0 for 0 <= i <= n-r) exactly over Q and keep
those with p_r != 0.  Continue c by each such rule (basis vectors with p_r != 0 and a few random
combinations) for 60 further terms and ask whether every new ratio is 1 or 1/3.
W130 claims this always holds once n >= d = r(r+1)/2.  We also record the largest n < d at which
some rule does leave {1, 1/3}, to show that the hypothesis is used (not claimed sharp by W130).
"""
from fractions import Fraction as F
import itertools, random
random.seed(130)

def nullspace(rows, ncols):
    M = [r[:] for r in rows]; piv = []; ri = 0
    for col in range(ncols):
        sel = next((k for k in range(ri, len(M)) if M[k][col] != 0), None)
        if sel is None:
            continue
        M[ri], M[sel] = M[sel], M[ri]
        pv = M[ri][col]; M[ri] = [v / pv for v in M[ri]]
        for k in range(len(M)):
            if k != ri and M[k][col] != 0:
                fct = M[k][col]; M[k] = [a - fct * b for a, b in zip(M[k], M[ri])]
        piv.append(col); ri += 1
        if ri == len(M):
            break
    basis = []
    for fc in [c for c in range(ncols) if c not in piv]:
        v = [F(0)] * ncols; v[fc] = F(1)
        for k, pc in enumerate(piv):
            v[pc] = -M[k][fc]
        basis.append(v)
    return basis

def stays(c, p, ext=60):
    r = len(p) - 1; s = list(c)
    for _ in range(ext):
        nxt = -sum(p[j] * s[len(s) - r + j] for j in range(r)) / p[r]
        if nxt not in (s[-1], s[-1] / 3):
            return False
        s.append(nxt)
    return True

for r in range(1, 6):
    d = r * (r + 1) // 2
    last_bad, tested = None, 0
    for n in range(r, d + 1):
        bad_here = 0
        for bits in itertools.product((0, 1), repeat=n):
            c = [F(1)]
            for b in bits:
                c.append(c[-1] / 3 if b else c[-1])
            rows = [c[i:i + r + 1] for i in range(n - r + 1)]
            basis = nullspace(rows, r + 1)
            rules = [v for v in basis if v[r] != 0]
            if len(basis) > 1:
                for _ in range(4):
                    w = [random.randint(-4, 4) for _ in basis]
                    v = [sum(wi * b[j] for wi, b in zip(w, basis)) for j in range(r + 1)]
                    if v[r] != 0:
                        rules.append(v)
            for p in rules:
                tested += 1
                if not stays(c, p):
                    bad_here += 1
                    break
        if bad_here:
            if n == d:
                raise SystemExit(f"COUNTEREXAMPLE to Step 1 at r={r}, n=d={d}")
            last_bad = n
    print(f"r={r}: d={d}; every rule on every prefix of length n=d keeps ratios in {{1,1/3}} "
          f"({tested} rule tests over n=r..d); largest n<d with a rule leaving {{1,1/3}}: {last_bad}")
