# Independent recomputation of the W217 constants (exact closed forms, 50 digits).
from decimal import Decimal as mpf, getcontext
getcontext().prec = 50
def log(x): return mpf(x).ln()
class _mp:
    @staticmethod
    def nstr(x, k): return format(x, '.%dg' % k)
mp = _mp
a = log(3)/log(2); f = a-1; g = 1-a/2
Cs = 1+f/g
print("alpha =", a)
print("f =", f, " g =", g)
print("C_* = 1+f/g =", Cs)
print("alpha/(2-alpha) =", a/(2-a))
print("ln3/ln(4/3) =", log(3)/log(mpf(4)/3))
for C in (1, 1.5, 2, 2.5, 3, 3.5, 3.8):
    print("C=%.2f  sup beta = 1-C/C_* = %s" % (C, mp.nstr(1-mpf(C)/Cs, 8)))
# N305 constants for comparison
print("N305 Subspace constant 1+1/(3/2+g/f) =", 1+1/(mpf(3)/2+g/f))
print("N305 elementary constant 1+1/(3+1/f) =", 1+1/(3+1/f))
# Feasibility of the section-3 parameter box for a grid of C, rho
bad = 0
for Ci in range(1, 382):
    C = mpf(Ci)/100
    if C >= Cs: break
    for k in range(1, 100):
        rho = (1-C/Cs)*k/100      # any rho in (0, 1-C/C_*)
        lo = max(1-rho, C); hi = Cs*(1-rho)
        if not lo < hi: bad += 1; continue
        Cp = (lo+hi)/2
        j = Cp-1+rho               # j/b to first order
        Delta = f*(1-rho)-g*(Cp-1+rho)
        if not (j > 0 and Delta > 0 and Cp > C): bad += 1
print("grid (C, rho) points where the section-3 box is empty or j<=0 or Delta<=0:", bad)
