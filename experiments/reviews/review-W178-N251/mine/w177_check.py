"""Independent replay of W177 sec. 4 (table) and its reflected 3x-1 control.
W176 word: S_i = ceil(i p/h) for i <= 2h, p/h - log_3 2 in (0, 1/h^2).  r = residue mod D=2^{2h}.
Starts x = t h D + r, t = 4, 5, 8.  Predict y_{i+h} = round((q + C'/x') y_i), i < h, with
q = 3^p/2^h exact, x' = x truncated to its top B = bitlength(h)+7 bits, C' = C rounded to 1/1000.
Mirror control: 3y-1 map, start t h D + (D - r) (the reflected residue), predictor (q - C'/x') y_i.
"""
import math
from fractions import Fraction as Fr
th = math.log(2)/math.log(3)
def admissible(h):
    p = math.ceil(h*th)
    return p if 0 < p/h - th < 1/h**2 else None
def run(h, p, t, s):
    N = 2*h; D = 1 << N
    S = [-((-i*p)//h) for i in range(N+1)]
    bits = [S[i+1]-S[i] for i in range(N)]
    a, c = 1, 0
    for j, b in enumerate(bits):
        if b: a, c = 3*a, 3*c + s*(1 << j)
    r = (-c*pow(a, -1, D)) % D
    x = t*h*D + r
    y = [x]
    for b in bits:
        assert y[-1] % 2 == b
        y.append((3*y[-1] + s)//2 if b else y[-1]//2)
    B = h.bit_length() + 7
    xt = (x >> (x.bit_length() - B)) << (x.bit_length() - B)
    C = h/(6*math.log(3)) + 1/12
    Cq = Fr(round(C*1000), 1000)
    q = Fr(3**p, 2**h)
    worst = Fr(0); hits = 0
    for i in range(h):
        pred = (q + s*Cq/xt)*y[i]
        err = abs(pred - y[i+h])
        hits += err < Fr(1, 2)
        worst = max(worst, err)
    return hits, float(worst), x >= h**3
print('admissible h <= 1100:', [h for h in range(2, 1101) if admissible(h)])
for h in (19, 84, 569, 1054):
    p = admissible(h)
    for s in (1, -1):
        rows = [run(h, p, t, s) for t in (4, 5, 8)]
        print('h=%4d p=%3d %s  hits per start %s / %d   largest error %.4f   x>=h^3: %s' % (
            h, p if p else -1, '3x+1' if s == 1 else '3x-1 reflected', [r[0] for r in rows], h,
            max(r[1] for r in rows), all(r[2] for r in rows)))
print('limsup constant 1/2 - (ln 2)^2/(4 ln 3) = %.4f' % (0.5 - math.log(2)**2/(4*math.log(3))))
