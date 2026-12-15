"""Exact census of tie choices in factor-three bands, including FALLING trends (rho < 1),
the case N266 sec. 2 adds to W178.

For a reduced slope p/d (0 < p < d) and a choice string ch[1..n]: the odd count before date i is
ceil(i p/d) off the ties i = d, 2d, ..., n d, and i p/d + ch at the ties (ch = 0 -> bits 01 around
the tie, ch = 1 -> bits 10).  N = n d + 1 decisions.  Starts: the least lift x0 < 2^N of the word,
and x0 + t 2^N for t = 1 and three random t in [2^40, 2^41) (high states).  Band of the N266
statement, with A > 0 AND rho > 0 both free:  A rho^j <= y_j < 3 A rho^j + c  (c = 1/2; the mirror
also with c = -1/2).  N266 sec. 2 predicts for 3x+1: at most two switches; for rho < 1 the shape
0*1*0*, for rho >= 1 the shape 1*0*1*.
usage: tie_census.py plus|minus
"""
import sys, os, random, math
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(__file__))

def word(p, d, ch):
    n = len(ch); N = n * d + 1
    S = []
    for i in range(N + 1):
        if i > 0 and i % d == 0: S.append(i * p // d + ch[i // d - 1])
        else: S.append(-((-i * p) // d))
    bits = [S[i + 1] - S[i] for i in range(N)]
    assert all(b in (0, 1) for b in bits)
    return bits

def lift(bits, sign):
    # x with the given parity word under y -> y/2, (3y+sign)/2 : solve mod 2^N
    a, c = 1, 0
    for j, b in enumerate(bits):
        if b: a, c = 3 * a, 3 * c + sign * (1 << j)
    D = 1 << len(bits)
    return (-c * pow(a, -1, D)) % D

def path(x, bits, sign):
    y = [x]
    for b in bits:
        assert y[-1] % 2 == b
        y.append((3 * y[-1] + sign) // 2 if b else y[-1] // 2)
    return y

def band_feasible(y, c):
    """exists A>0, rho>0: A rho^j <= y_j < 3 A rho^j + c for all j. Pairwise slope test in log rho,
    floats with an exact fallback.  Returns (feasible, log-rho interval midpoint or None)."""
    if min(y) <= 0 or any(v - c <= 0 for v in y): return (False, None)
    u = [Fr(v) - c for v in y]                       # need u_j < 3 A rho^j  (strict)
    lu = [math.log(v.numerator) - math.log(v.denominator) for v in u]
    ly = [math.log(v) for v in y]; l3 = math.log(3)
    cand = []
    for j in range(len(y)):
        for i in range(j):
            d = j - i
            cand.append(((lu[j] - ly[i] - l3) / d,     # rho^d > u_j/(3 y_i)
                         (ly[j] - lu[i] + l3) / d, i, j))  # rho^d < 3 y_j/u_i
    lo = max(a for a, b, i, j in cand); hi = min(b for a, b, i, j in cand)
    if hi - lo > 1e-11: return (True, (lo + hi) / 2)
    if hi - lo < -1e-11: return (False, None)
    # near tie: every near-extreme pair decided exactly (strict inequalities on both sides)
    lows = [(u[j] / (3 * y[i]), j - i) for a, b, i, j in cand if a > lo - 1e-10]
    highs = [(3 * Fr(y[j]) / u[i], j - i) for a, b, i, j in cand if b < hi + 1e-10]
    global EXACT
    EXACT += 1
    for ra, da in lows:
        for rb, db in highs:
            if not ra ** db < rb ** da: return (False, None)
    return (True, (lo + hi) / 2)

EXACT = 0
def switches(ch): return sum(a != b for a, b in zip(ch, ch[1:]))
def shape(ch, first):
    s = ''.join(map(str, ch)); o = '1' if first == '0' else '0'
    return s.lstrip(first).lstrip(o).lstrip(first) == ''

if __name__ == '__main__':
    sign = 1 if (sys.argv[1] if len(sys.argv) > 1 else 'plus') == 'plus' else -1
    cs = [Fr(1, 2)] if sign == 1 else [Fr(1, 2), Fr(-1, 2)]
    configs = [(1, 2, 10), (1, 3, 9), (2, 5, 8), (3, 5, 8), (1, 4, 8), (2, 7, 6), (2, 3, 9), (3, 4, 8)]
    rng = random.Random(7)
    print('map 3x%s1; band A rho^j <= y_j < 3 A rho^j + c, A and rho > 0 free' % ('+' if sign == 1 else '-'))
    print('p/d (rho = 3^(p/d)/2) n | c | feasible/tested | distinct words | max switches (example) | >2 switches | rho<1 paths not 0*1*0* | rho>=1 paths not 1*0*1*')
    for p, d, n in configs:
        big = [rng.randrange(1 << 40, 1 << 41) for _ in range(3)]
        for c in cs:
            feas = tested = 0; words = set(); mx = 0; ex = None; over2 = bad_lo = bad_hi = 0
            for code in range(1 << n):
                ch = [(code >> k) & 1 for k in range(n)]
                bits = word(p, d, ch); N = len(bits); x0 = lift(bits, sign)
                for t in [0, 1] + big:
                    x = x0 + t * (1 << N)
                    if x <= 0: continue
                    y = path(x, bits, sign); tested += 1
                    ok, mid = band_feasible(y, c)
                    if not ok: continue
                    feas += 1; words.add(tuple(ch)); sw = switches(ch)
                    if sw > mx: mx, ex = sw, ''.join(map(str, ch))
                    if sw > 2: over2 += 1
                    if mid < 0 and not shape(ch, '0'): bad_lo += 1
                    if mid >= 0 and not shape(ch, '1'): bad_hi += 1
            print('%d/%d (%.4f) n=%d | c=%s | %d/%d | %d | %d %s | %d | %d | %d' % (
                p, d, 3 ** (p / d) / 2, n, c, feas, tested, len(words), mx, ex, over2, bad_lo, bad_hi), flush=True)
    print('near-ties decided exactly:', EXACT)
