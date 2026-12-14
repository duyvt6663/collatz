"""Referee: independent recomputation of the W87 numbers (Decimal logs at 70 digits, own phase code).
W(k,c) is evaluated by brute force: at every wrap point v = 3/q_i (and v = 1) each phase R(v/2^j) is
normalised directly from the exact rational v/2^j; plus a dense float scan of v in [1,3) as a sanity check."""
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as F
import random, math
getcontext().prec = 70
ln2, ln3 = Dc(2).ln(), Dc(3).ln()
B = 2075 << 60; H = 25250 << 60
N, a = 217976794617, 137528045312
D = N*ln2 - a*ln3
print("N, a", N, a, " D =", +D)

def R(t):                       # the unique 3^e * t in [1,3), exact
    t = F(t)
    while t < 1: t *= 3
    while t >= 3: t /= 3
    return t

def W(k, c):
    d = 1 - F(k, 3*B)
    q = [R(F(1, 2**j)) for j in range(k)]
    cands = [F(1)] + [3/qi for qi in q if 3/qi < 3]
    best, arg = None, None
    for v in cands:
        s = sum(max(F(0), 1/(d*R(v*qj)) - c) for qj in q)
        if best is None or s > best: best, arg = s, v
    # dense float scan: must never exceed the exact maximum
    df, qf = float(d), [math.log(float(x), 3) for x in q]
    random.seed(k)
    worst = 0.0
    for _ in range(20000):
        lv = random.random()
        s = sum(max(0.0, 1/(df*3**((lv+x) % 1)) - float(c)) for x in qf)
        worst = max(worst, s)
    return best, arg, worst, len(cands)

def E(k, ratio):
    d = 1 - F(k, 3*B); bound = F(ratio)/d
    return sum(2**sum(1 for j in range(k+1) if j != t and 3*R(F(2)**(t-j)) <= bound) for t in range(k+1))

E81 = E(81, 4)
W81, v81, scan81, nc81 = W(81, 0)
print("E(81,4) =", E81)
print("W(81,0) = %.10f at v=%.6f (%d wrap points tried); float scan max %.10f" % (float(W81), float(v81), nc81, scan81))
b = F(B, 2**81)
s_real = (4*B*D - Dc(b.numerator)/Dc(b.denominator)*N - E81 - 81) / (Dc(W81.numerator)/Dc(W81.denominator) - 81*Dc(b.numerator)/Dc(b.denominator))
print("windows: s >", +s_real, "-> s >=", int(s_real) + 1)
theta = F(57, 100); rho = theta*B/H
V, v232, scan232, nc232 = W(232, theta)
Cw = 1 - rho + F(B, H)*V
print("W(232,0.57) = %.10f at v=%.6f (%d wrap points); float scan max %.10f" % (float(V), float(v232), nc232, scan232))
print("per-witness excess C = %.10f" % float(Cw))
dec = lambda f: Dc(f.numerator)/Dc(f.denominator)
M_real = (3*B*D - dec(rho)*a - 232) / dec(Cw)
print("witnesses: M >", +M_real, "-> M >=", int(M_real) + 1)
print("3BD/a =", +(3*B*D/a), " rho =", +dec(rho), " (3BD - rho a) =", +(3*B*D - dec(rho)*a))
# 60-step lemma: no two successive odd inputs in 60 steps => x_60 < B for x_0 < 2^81
print("2^81*3^30/2^60/d60 < B:", F(2**81*3**30, 2**60)/(1 - F(60, 3*B)) < B)
# conditional endpoint under verification below H
L2 = ln2/ln3  # log_3 2
x = ln2 and (ln3/ln2)
cf, y = [], x
for _ in range(30):
    ai = int(y); cf.append(ai); y = 1/(y - ai)
conv = []; h0, h1, k0, k1 = 1, cf[0], 0, 1
conv.append((h1, k1))
for ai in cf[1:]:
    h0, h1 = h1, ai*h1 + h0; k0, k1 = k1, ai*k1 + k0; conv.append((h1, k1))
print("cf(log2 3) =", cf[:22])
p, q = 1193652440098, 753110839881
print("(p,q) convergent:", (p, q) in conv, " N q - a p =", N*q - a*p, " p/q<log2 3<N/a:", Dc(p)/q < x < Dc(N)/a)
print("margin 3HD - 0.57a - 220 =", +(3*H*D - Dc('0.57')*a - 220), " 3H ln2/a =", +(3*H*ln2/a))
print("N+p =", N + p)
# what level would be needed for the W85-type exclusion at (N,a) with theta=0.57 and 220
need = (Dc('0.57')*a + 220)/(3*D*2**60)
print("verification level needed for N-pair at theta=0.57: %.4f * 2^60" % need)
