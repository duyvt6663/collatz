"""Sign-blindness and 5n+1 controls for W129.

(1) Every step of W129 uses only T(x)+1 <= (3/2)(x+1), the affine form of a parity word and the
    2-adic copy rule; all hold for 3n-1 (checked on real orbits in w129_gap_congruence.py).
    So W129 holds verbatim for the mirror.  It does not conflict with the mirror's cycles because
    its hypothesis 'four distinct block-start states' fails on a cycle once m >= period.
    We show this on every cycle of both maps: the parity sequence is periodic, hence fixed by a
    uniform substitution (so the substitution corollary really needs distinct states), and for
    m >= period four blocks with <= 2 words never start at 4 distinct states (gaps <= 3).
(2) 5n+1: the analogue of f is log2(5/2) > 1, so 2 - 3f < 0 and the triangle is empty: the
    method says nothing there, as it must not.
"""
import math

def T(x, q, s):
    return (q * x + s) // 2 if x & 1 else x // 2

def cycle(x0, q, s):
    c = [x0]; y = T(x0, q, s)
    while y != x0:
        c.append(y); y = T(y, q, s)
    return c

for name, x0, q, s in [("3n+1 cycle {1,2}", 1, 3, 1), ("3n-1 cycle {1}", 1, 3, -1),
                       ("3n-1 cycle through 5", 5, 3, -1), ("3n-1 cycle through 17", 17, 3, -1)]:
    cyc = cycle(x0, q, s); p = len(cyc); par = [y & 1 for y in cyc]
    worst = 0
    for m in range(1, 60):
        for start in range(p):
            for g in [(a, b, c) for a in range(4) for b in range(4) for c in range(4)]:
                st = [start, start + m + g[0], start + 2*m + g[0] + g[1], start + 3*m + sum(g)]
                X = {cyc[t % p] for t in st}
                W = {tuple(par[(t + j) % p] for j in range(m)) for t in st}
                if len(W) <= 2 and len(X) == 4:
                    worst = max(worst, m)
    print(f"{name}: shortcut period {p}, states {sorted(cyc)}, parity {''.join(map(str, par))}; "
          f"two words with four distinct states only for m <= {worst} (< period {p})")
    assert worst < p
f5 = math.log2(2.5)
print(f"5n+1: f = log2(5/2) = {f5:.4f}; 2 - 3f = {2 - 3*f5:.4f} < 0, so W129's triangle is empty")
