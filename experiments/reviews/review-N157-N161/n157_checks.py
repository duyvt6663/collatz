# Independent checks for N157 (reviewer's own code). Exact integer arithmetic throughout.
import random
from fractions import Fraction as F
random.seed(157)
def T(x, s=+1):  # shortcut map; s=+1 Collatz, s=-1 mirror 3n-1
    return x//2 if x%2==0 else (3*x+s)//2
# 1. The "100" obstruction: actual bits 1,0,0 at inputs u0,u1,u2 => u2 = 4 mod 6 (mirror: 2 mod 6),
#    and the odd integer (u2-s)/3 reaches u2/2 in one step with one extra odd step.
for s, res in [(+1,4),(-1,2)]:
    bad = 0
    for u0 in range(1, 200001, 2):
        u1 = T(u0, s); u2 = T(u1, s)
        if u1%2==0 and u2%2==0:
            y = (u2 - s)//3
            if not (u2%6==res and (u2-s)%3==0 and y%2==1 and y>0 and T(y,s)==u2//2): bad += 1
    print("100-triple obstruction, sign %+d: residue %d mod 6, counterexamples in odd u0<200000: %d" % (s,res,bad))
# 2. Alignment identity (including longer rivals, j<i) and the bound y <= x_i * exp(E_actual(l)).
def ancestors(x, depth, s=+1):
    # all (y, steps, odd count) with T^steps(y) = x, steps <= depth, y > 0
    out = [(x,0,0)]; layer = [(x,0)]
    for t in range(1, depth+1):
        nxt = []
        for z, a in layer:
            nxt.append((2*z, a))
            if (2*z - s) % 3 == 0:
                y = (2*z - s)//3
                if y > 0 and y % 2 == 1: nxt.append((y, a+1))
        layer = nxt; out += [(y,t,a) for y,a in layer]
    return out
H = 14
viol_id = viol_y = checked = 0; longer = 0
for trial in range(60):
    x0 = random.randrange(10**12, 10**13)
    xs = [x0]
    for _ in range(80): xs.append(T(xs[-1]))
    odd = [1 if v%2 else 0 for v in xs]
    Pc = [F(1)]
    for k in range(80): Pc.append(Pc[-1]*(F(3,2) if odd[k] else F(1,2)))   # P_u from date 0
    i = 30
    for l in range(0, H+1):
        tgt = xs[i+l]
        act_mult = Pc[i+l]/Pc[i]
        Ecorr = 1
        for k in range(i, i+l):
            if odd[k]: Ecorr *= (1 + F(1, 3*xs[k]))
        best_brute = F(0)
        for y, sst, a in ancestors(tgt, H):
            mult = F(3**a, 2**sst); ratio = mult/act_mult
            j = i + l - sst
            d = a - sum(odd[j:i+l])
            checked += 1
            if ratio != F(3)**d * Pc[i]/Pc[j]: viol_id += 1
            if ratio >= 1:
                if sst > l: longer += 1
                if F(y) > xs[i]*Ecorr: viol_y += 1
            best_brute = max(best_brute, ratio)
print("alignment identity ratio = 3^d P_i/P_j: %d rival paths checked, %d violations" % (checked, viol_id))
print("rivals with ratio >= 1: y <= x_i*prod(1+1/(3u)) violations: %d (of which longer rivals s>l: %d)" % (viol_y, longer))
# 3. Formula max_j (P_i/P_j) 3^g(j, i+l-j) equals the brute-force maximum (no truncation D here).
mism = 0
for trial in range(30):
    x0 = random.randrange(10**12, 10**13)
    xs = [x0]
    for _ in range(80): xs.append(T(xs[-1]))
    odd = [1 if v%2 else 0 for v in xs]
    Pc = [F(1)]
    for k in range(80): Pc.append(Pc[-1]*(F(3,2) if odd[k] else F(1,2)))
    i = 30
    for l in range(0, H+1):
        tgt = xs[i+l]; anc = ancestors(tgt, H)
        brute = max(F(3**a,2**sst)/(Pc[i+l]/Pc[i]) for y,sst,a in anc)
        form = F(0)
        for j in range(i+l-H, i+l+1):
            t = i+l-j
            g = max(a for y,sst,a in anc if sst==t) - sum(odd[j:i+l])
            form = max(form, Pc[i]/Pc[j]*F(3)**g)
        if form != brute: mism += 1
print("max formula vs brute force over s<=%d: %d mismatches" % (H, mism))
# 4. Binomial constant: floor(J/3) q(1-q)^2 > 25000 R for J = ceil(1e6 R)
import math
q = math.log(2)/math.log(3)
print("q(1-q)^2 = %.6f ; (1e6/3) q(1-q)^2 = %.1f  (> 25000 needed); exp(-25000/8 R) vs loss exp(8R): exponent %.0f R" % (q*(1-q)**2, 1e6/3*q*(1-q)**2, -25000/8+8))
