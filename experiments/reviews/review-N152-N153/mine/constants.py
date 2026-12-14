# Independent high-precision recomputation of the N152/N153 constants (Decimal, built-in ln).
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60
def pi_dec():
    # Gauss-Legendre (independent of the author's Machin series)
    getcontext().prec += 10
    a, b, t, p = Dm(1), 1/Dm(2).sqrt(), Dm(1)/4, Dm(1)
    for _ in range(12):
        an = (a+b)/2; b = (a*b).sqrt(); t -= p*(a-an)**2; a = an; p *= 2
    getcontext().prec -= 10
    return +((a+b)**2/(4*t))
PI = pi_dec()
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
q = ln2/ln3; r = 1-q
h = -q*q.ln() - r*r.ln()
beta = h/ln2
V = q*r*ln3**2
C3 = 27*PI**2*V/(8*h*beta)
C = C3 ** (Dm(1)/3)
cmax = 2/(3*(1/q).ln())
print("pi      =", str(PI)[:30])
print("q       =", str(q)[:22], " r =", str(r)[:22])
print("h (nats)=", str(h)[:22], " beta = h/ln2 =", str(beta)[:22])
print("V       =", str(V)[:22])
print("C^3     =", str(C3)[:22])
print("C       =", str(C)[:22])
print("2/(3 ln(1/q)) =", str(cmax)[:22])
# optimisation u(D-u)^2 on [0,D]: max 4D^3/27 at u=D/3 (grid check, D=1)
best = max((i/10**5*(1-i/10**5)**2, i/10**5) for i in range(10**5+1))
print("max u(1-u)^2 on grid:", best, " 4/27 =", 4/27)
# check that D=C is exactly where 4D^3/27 = pi^2 V/(2 h beta)
print("4C^3/27 - pi^2 V/(2 h beta) =", float(4*C3/27 - PI**2*V/(2*h*beta)))
# Section-high-state limit: beta*4D^3/27 vs pi^2V/(2h) at D=C
print("beta*4C^3/27 - pi^2 V/(2h) =", float(beta*4*C3/27 - PI**2*V/(2*h)))
# N153: word probabilities and the exponent condition
import math
qf, rf = float(q), float(r)
p2 = qf**27*rf**14; p1 = qf**26*rf**15
print("N153 base probs (j=0): gain-two word q^27 r^14 = %.4e, gain-one word q^26 r^15 = %.4e" % (p2, p1))
print("  N needed for one expected occurrence at j=0: %.3e and %.3e" % (1/p2, 1/p1))
for c in (1.0, 1.4, 1.44):
    print("  c=%.2f: p ~ L^-%.4f vs error scale L^-2/3 ln L; margin exponent %.4f" % (c, c*math.log(1/qf), 2/3 - c*math.log(1/qf)))
for N10 in (12, 30, 100, 1000):
    L = N10*math.log(10); w = L**(1/3)
    print("  N=1e%d: lnlnN=%.2f -> j<= %.1f ; N152 extra factor exp(C w)= e^%.2f (w=%.3f), vs (lnN)^3 = e^%.2f" % (N10, math.log(L), float(cmax)*math.log(L), float(C)*w, w, 3*math.log(L)))
