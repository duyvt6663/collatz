"""Exact checks of the numbers in W129 (and the W130/W131 constants), independent of the author.

f = log2(3/2), q = log2 3 = 1 + f.  We bracket f by rationals certified with integer powers
(2^(1+f) = 3), then check every affine claim at the triangle vertices for every f in the
bracket (all claims are affine in (u, v) and monotone in f on the bracket, so checking both
bracket ends at each vertex is enough; we also scan a fine grid as a belt-and-braces check).
"""
from fractions import Fraction as Fr
import math

# certified bracket: 2^158496 < 3^100000 < 2^158497  <=>  0.58496 < f < 0.58497
assert 2**158496 < 3**100000 < 2**158497
lo, hi = Fr(58496, 100000), Fr(58497, 100000)
f = math.log2(1.5); q = math.log2(3)
print("f =", repr(f))

# headline constants
print("U/m floor, adjacent blocks  (2-3f)/2      =", (2-3*f)/2, " doc: 0.1225562489...")
print("G/m floor, fixed seed       (2-3f)/(1+3f) =", (2-3*f)/(1+3*f), " doc: 0.0889736868...")
print("start-date coefficient     (1-1.5f)/f    =", (1-1.5*f)/f, " doc: 0.209511...")
print("3*0.029 = 0.087 < (2-3f)/(1+3f):", 3*0.029 < (2-3*f)/(1+3*f))
print("ratio 1.029 trimming: 3*0.029*(1+3f) =", 3*0.029*(1+3*f), "< 2-3f =", 2-3*f)

def verts(F):
    return [(Fr(0), Fr(0)), ((2-3*F)/2, Fr(0)), (Fr(0), (2-3*F)/(1+3*F))]

worst = dict(cD=-9, ck=-9, dom=9, x1=9)
for j in range(0, 1001):
    F = lo + (hi-lo)*Fr(j, 1000)
    for (u, v) in verts(F):
        cD = F + u + (1+2*F)*v                       # log2|Delta| / m
        ck = 2*F + u + F*v - 1                       # log2 k / m
        dom = (1+F)*((1-u)/F - 1 - v) - (cD + Fr(8, 100))   # 3^a beats |Delta| by 2^(0.08m)
        x1 = 1 - (u + F*(1+v))                       # X1 < 2^m margin
        worst['cD'] = max(worst['cD'], cD); worst['ck'] = max(worst['ck'], ck)
        worst['dom'] = min(worst['dom'], dom); worst['x1'] = min(worst['x1'], x1)
        # Subspace exponent: 3f+2u+(1+3f)v-2 <= 0 on the triangle (= 0 on the hypotenuse)
        assert 3*F + 2*u + (1+3*F)*v - 2 <= 0
print("max Delta coefficient over triangle =", float(worst['cD']), "(doc: below 0.779)")
print("max k coefficient over triangle     =", float(worst['ck']), "(doc: below 0.293)")
print("min dominance margin (after 0.08)   =", float(worst['dom']), "(doc: > 0)")
print("min X1 < 2^m margin                 =", float(worst['x1']))
assert worst['cD'] < Fr(779, 1000) and worst['ck'] < Fr(293, 1000) and worst['dom'] > 0 and worst['x1'] > 0

# W130 numbers
r = 90
assert r*(r+1)//2 <= 4096 < 91*92//2
l = 2*r; B = (l+1)**2 * 3**l
print("W130: r=90 fits n=4096 (r(r+1)/2 =", r*(r+1)//2, "; r=91 needs", 91*92//2, ")")
print("      log2(4*2^76*6^l*B) =", math.log2(4) + 76 + math.log2(6**l * B), "< 4096")
assert 2**4096 > 4 * 2**76 * 6**l * B
print("      12^r version: log2((4*2^76+1)*12^90) =", math.log2(4*2**76+1) + 90*math.log2(12))

# W131 / N175 numbers
print("W131: 1/(4q+2) =", 1/(4*q+2), " f/(4q) =", f/(4*q), " (need 1/(4q+2) > f/(4q))")
eta = 0.75*q - 1
print("      odd fraction 3/4: eta = 3q/4-1 =", eta, " eta/(4q) =", eta/(4*q), "(doc: over 2.97%)")
w = 2 + 1/(2*q)
print("      window factor 2+1/(2q) =", w, "(N175: ~2.315)")
print("      first alternative r/n >=", (w-1)/((4*q+2)*w), " second r/n >=", 1/(4*q*w), " 1/(8q+2) =", 1/(8*q+2))
print("      table steps ceil(2.316 b):", [(b, (2316*b+999)//1000) for b in (16, 32, 64)])
print("all constant checks passed")
