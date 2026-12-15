"""Independent exact census of tie choices on real integer paths (W178 sec. 4, N254 regimes).

For a resonant slope p/d (0<p/d<1, p/d >= log_3 2) and a choice string ch[1..n], build the
parity word whose cumulative odd count is ceil(i p/d) off the ties i = d,2d,..,nd and
i p/d + ch at the ties (ch=0: lower count, bits '01' around the tie; ch=1: upper count, '10').
N = n d + 1.  Starts: the least lift x0 < 2^N and x0 + t 2^N for several t (small and huge).
Band test, with A > 0 and rho >= 1 BOTH free:
     A rho^j <= y_j  and  y_j < 3 A rho^j + c   (strict, W178)   or  <= (closed, N254)
Feasible iff max(L,0) < U (strict) / <= (closed) in log rho, where
   L = max_{b<a} [ln(y_a - c) - ln(3 y_b)]/(a-b),  U = min_{a<b} [ln(3 y_b) - ln(y_a - c)]/(b-a).
Floats rank candidates; 90-digit Decimal logs decide; exact rational powers settle ties.
W178 predicts, for c = 1/2 (strict) and the 3x+1 map: Z<1 <-> '10' <-> ch=1, so the choice
string must have the shape 1*0*1*  (at most two switches).
"""
import math, random, sys
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
getcontext().prec = 90

def word(p, d, ch):
    n = len(ch); N = n*d + 1
    S = []
    for i in range(N+1):
        if i > 0 and i % d == 0:
            S.append(i*p//d + ch[i//d - 1])
        else:
            S.append(-((-i*p)//d))
    bits = [S[i+1]-S[i] for i in range(N)]
    assert all(b in (0, 1) for b in bits)
    return bits

def lift(bits, sign):
    a, c = 1, 0
    for j, b in enumerate(bits):
        if b:
            a, c = 3*a, 3*c + sign*(1 << j)
    D = 1 << len(bits)
    return (-c*pow(a, -1, D)) % D

def orbit(x, bits, sign):
    y = [x]
    for b in bits:
        assert y[-1] % 2 == b
        y.append((3*y[-1]+sign)//2 if b else y[-1]//2)
    return y

def dln(v):  # v: int or Fraction > 0
    v = Fr(v)
    return Decimal(v.numerator).ln() - Decimal(v.denominator).ln()

def feasible(y, c, closed):
    N = len(y)
    if min(y) <= 0: return False
    fy = [math.log(v) for v in y]
    fyc = [None if v - c <= 0 else math.log(v) + math.log1p(-float(c)/v) for v in y]
    l3 = math.log(3)
    Lc, Uc = [], []   # (value, a, b)
    for a in range(N):
        if fyc[a] is None: continue
        for b in range(N):
            if a == b: continue
            if b < a:
                Lc.append(((fyc[a] - l3 - fy[b])/(a-b), a, b))
            else:
                Uc.append(((l3 + fy[b] - fyc[a])/(b-a), a, b))
    Lf = max([v for v, _, _ in Lc], default=-1e300); Uf = min([v for v, _, _ in Uc], default=1e300)
    lo = max(Lf, 0.0)
    if Uf - lo > 1e-9: return True
    if Uf - lo < -1e-9: return False
    # precise: candidates within 1e-9 of the float extremes
    D3 = Decimal(3).ln()
    def Lval(a, b): return (dln(Fr(y[a]) - c) - D3 - dln(y[b]))/(a-b)
    def Uval(a, b): return (D3 + dln(y[b]) - dln(Fr(y[a]) - c))/(b-a)
    Ld = [(Lval(a, b), a, b) for v, a, b in Lc if v > Lf - 1e-9]
    Ud = [(Uval(a, b), a, b) for v, a, b in Uc if v < Uf + 1e-9]
    LD = max(Ld) if Ld else None; UD = min(Ud) if Ud else None
    lov = max(LD[0], Decimal(0)) if LD else Decimal(0)
    if UD is None: return True
    m = UD[0] - lov
    if m > Decimal('1e-70'): return True
    if m < Decimal('-1e-70'): return False
    # exact tie: compare r_L^(mU) with r_U^(mL) (or r_U with 1)
    global EXACT; EXACT += 1
    aU, bU = UD[1], UD[2]; rU = Fr(3*y[bU]) / (Fr(y[aU]) - c); mU = bU - aU
    if LD is None or LD[0] <= 0:
        cmp = (rU > 1) - (rU < 1)
    else:
        aL, bL = LD[1], LD[2]; rL = (Fr(y[aL]) - c)/Fr(3*y[bL]); mL = aL - bL
        lhs, rhs = rU**mL, rL**mU
        cmp = (lhs > rhs) - (lhs < rhs)
    return cmp > 0 or (closed and cmp == 0)

def switches(ch): return sum(u != v for u, v in zip(ch, ch[1:]))
def shape_101(ch):  # matches 1*0*1*
    s = ''.join(map(str, ch)).lstrip('1').lstrip('0').lstrip('1')
    return s == ''

EXACT = 0
def census(p, d, n, sign, cases, ts, seed=1):
    rng = random.Random(seed)
    big = [rng.randrange(1 << 40, 1 << 41) for _ in range(3)]
    res = {k: dict(paths=0, feas=0, words=set(), maxsw=0, bad_shape=0, ex=None) for k in cases}
    for code in range(1 << n):
        ch = [(code >> i) & 1 for i in range(n)]
        bits = word(p, d, ch)
        x0 = lift(bits, sign); N = len(bits)
        for t in list(ts) + big:
            x = x0 + t*(1 << N)
            if x == 0: continue
            y = orbit(x, bits, sign)
            for key in cases:
                c, closed = key
                r = res[key]; r['paths'] += 1
                if feasible(y, c, closed):
                    r['feas'] += 1; r['words'].add(tuple(ch))
                    sw = switches(ch)
                    if sw > r['maxsw']: r['maxsw'] = sw; r['ex'] = (''.join(map(str, ch)), x)
                    if not shape_101(ch): r['bad_shape'] += 1
    return res

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'plus'
    sign = 1 if which == 'plus' else -1
    H = Fr(1, 2)
    cases = [(H, False), (H, True), (Fr(3, 4), True), (Fr(9, 10), True), (Fr(99, 100), True),
             (Fr(1), True), (Fr(2), True), (Fr(4), True), (Fr(27), True)]
    if sign == -1:
        cases = [(-H, False), (H, False)] + cases[2:]
    configs = [(2, 3, 9), (3, 4, 8), (4, 5, 7), (5, 7, 6), (7, 11, 5), (8, 11, 5)]
    if len(sys.argv) > 2: configs = [configs[int(sys.argv[2])]]
    ts = range(0, 2)
    print('map 3x%s1; starts x0 + t 2^N, t in {0,1} and 3 random t in [2^40,2^41)' % ('+' if sign == 1 else '-'))
    print('cols: p/d n | c strict/closed | feasible paths / tested | distinct feasible words | max switches (example) | violations of shape 1*0*1*')
    for p, d, n in configs:
        res = census(p, d, n, sign, cases, ts)
        for (c, closed), r in res.items():
            print('%d/%d n=%d | c=%s %s | %d/%d | %d | %d %s | %d' % (p, d, n, c, 'closed' if closed else 'strict',
                  r['feas'], r['paths'], len(r['words']), r['maxsw'], r['ex'][0] if r['ex'] else '-', r['bad_shape']))
        sys.stdout.flush()
    print('exact tie resolutions:', EXACT)
