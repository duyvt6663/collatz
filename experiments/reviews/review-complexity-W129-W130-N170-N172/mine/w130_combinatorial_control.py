"""Control: without Collatz arithmetic, the square-root bound is false.

Take a 0/1 'parity' word with ones only at positions p_1 < p_2 < ... where p_{k+1} = (p_k + 2)^2.
It is not eventually periodic.  On c_0..c_n with n = p_{k+1}, the polynomial (E - 1) E^(p_k + 1)
annihilates c (c is constant from p_k + 1 to p_{k+1}), so the shortest rule has order <= p_k + 2,
far below (sqrt(8n+1) - 1)/2 for large k.  We verify the annihilation exactly and compute the true
minimal order (exact Massey over Q) on the first few prefixes.  W130's bound therefore really uses
the fixed integer seed (Step 3): a seed realizing this word must satisfy 4x+1 >= 2^n / 12^r.
"""
from fractions import Fraction as F
import math

def massey(seq):
    C, B = [F(1)], [F(1)]; L, m, b = 0, 1, F(1)
    for n, sn in enumerate(seq):
        d = sn + sum(C[i] * seq[n - i] for i in range(1, L + 1))
        if d == 0:
            m += 1; continue
        T = C[:]; coef = d / b
        C = C + [F(0)] * max(0, len(B) + m - len(C))
        for i, bi in enumerate(B):
            C[i + m] -= coef * bi
        if 2 * L <= n:
            L, B, b, m = n + 1 - L, T, d, 1
        else:
            m += 1
    return L

ps = [1]
while len(ps) < 4:
    ps.append((ps[-1] + 2) ** 2)
N = ps[-1]
bits = [1 if i in ps else 0 for i in range(N + 1)]
c = [F(1)]
for b in bits:
    c.append(c[-1] / 3 if b else c[-1])
for k in range(len(ps) - 1):
    n = ps[k + 1]; r = ps[k] + 2
    assert all(c[i + r] - c[i + r - 1] == 0 for i in range(0, n - r + 1))
    L = massey(c[:n + 1]) if n <= 300 else None
    print(f"ones at {ps[:k+2]}: n={n}, rule (E-1)E^{ps[k]+1} of order {r} valid on c_0..c_n"
          f"{'' if L is None else f' (exact minimal order {L})'}; sqrt bound (sqrt(8n+1)-1)/2 = {(math.sqrt(8*n+1)-1)/2:.1f}; "
          f"W130 would need 4x+1 >= 2^n/12^{r}, i.e. log2 x >~ {n - r*math.log2(12) - 2:.0f}")
