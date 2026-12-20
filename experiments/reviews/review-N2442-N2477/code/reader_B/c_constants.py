"""Audit N2477: numerical constants, at 60 digits with mpmath and again in floats."""
from mpmath import mp, mpf, log, sqrt, floor
import math
mp.dps = 60
log2 = lambda t: log(t) / log(2)
alpha = log2(3)
d = 1 - alpha / 2
c = 1 / d
lam = log2(mpf(3) + mpf(1) / 4096)
delta = 2 / lam - 1
print("alpha=log2 3          =", mp.nstr(alpha, 20))
print("d=1-alpha/2           =", mp.nstr(d, 20))
print("1/d                   =", mp.nstr(c, 20))
print("log2(3+1/4096)        =", mp.nstr(lam, 20))
print("delta                 =", mp.nstr(delta, 20), " > .2617 :", delta > mpf('0.2617'))
print("1+delta = 2/lambda    =", mp.nstr(1 + delta, 20), " <= 2 :", 1 + delta <= 2)
print("5-1/d                 =", mp.nstr(5 - c, 20))
print("delta*(5-1/d)         =", mp.nstr(delta * (5 - c), 20), " >= .0474 :", delta * (5 - c) >= mpf('0.0474'))
print("(5-1/d) <= .1812      :", 5 - c <= mpf('0.1812'))
d2 = 2 / log2(mpf(7) / 2) - 1
d3 = 2 / log2(mpf(10) / 3) - 1
d0 = 2 / alpha - 1
print("floor-2 constant 2/log2(3+1/2)-1 =", mp.nstr(d2, 20), " positive:", d2 > 0)
print("  (sharper, odd inputs are >=3) 2/log2(3+1/3)-1 =", mp.nstr(d3, 20))
print("  limiting value 2/log2(3)-1 =", mp.nstr(d0, 20))
print("constant needed in (3) from the proof with the true floor maximum M=150: (1+delta)*150+1 =", mp.nstr((1 + delta) * 150 + 1, 12))
print("constant from the proof with M=1000: (1+delta)*1000+1 =", mp.nstr((1 + delta) * 1000 + 1, 12), " <= 2001")
# N2442 constants used
print("alpha/(1-sqrt(.88))   =", mp.nstr(alpha / (1 - sqrt(mpf('0.88'))), 12), " < 26")
print("1/(1-.88)             =", mp.nstr(1 / (1 - mpf('0.88')), 12), " < 9")
# d(R-1)-alpha*sqrt(uR) > .12R for R>400u, u>=1:  worst case sqrt(uR)=R/20
R = mpf(400)
print("block gain check at R=400,u=1: d(R-1)-alpha*sqrt(uR) - .12R =", mp.nstr(d * (R - 1) - alpha * sqrt(R) - mpf('0.12') * R, 10))
print("  threshold R* with (d-.12-alpha/20)R = d :", mp.nstr(d / (d - mpf('0.12') - alpha / 20), 10))
# explicit constants in (4) for good starts:
#  |S_a|+log2 x_a <= |S_j| + log2 x_j + 2|a-j|,  |S_j|<=52 sqrt(bu)/alpha, log2 x_j<=log2(1+4b)+400u, |a-j|<=(400u+26 sqrt(bu))/d+1
A1 = 52 / alpha + 2 * 26 / d
A2 = 400 + 2 * 400 / d
print("good starts: |S_a|+log2(T^a x) <= %s*sqrt(bu) + %s*u + log2(1+4b) + 2" % (mp.nstr(A1, 8), mp.nstr(A2, 8)))
print("  with u=5 log2 b: %s*sqrt(b log2 b) + %s*log2 b + log2(1+4b) + 2" % (mp.nstr(A1 * sqrt(5), 8), mp.nstr(A2 * 5, 8)))
# range of b where u=5 log2 b satisfies 1<=u<=b
bad = [b for b in range(1, 2000) if not (1 <= 5 * math.log2(b) <= b)]
print("b in [1,2000) with u=5log2(b) outside [1,b]:", bad)
# where is the N2442 chain non-trivial (b > 400u)?
b = 2
while b <= 400 * 5 * math.log2(b):
    b += 1
print("smallest b with b > 400*5*log2(b):", b)
# L = 5b - a
da = float(d)
mn = None
for b in range(1, 200001):
    a = int(floor(mpf(b) / d)) if b % 5000 == 0 else int(b / da)
    L = 5 * b - a
    assert L >= 1 and 0 <= L - b * (5 - 1 / da) < 1 + 1e-6, (b, a, L)
    r = L / b
    mn = r if mn is None else min(mn, r)
print("for 1<=b<=200000: L=5b-floor(b/d) is an integer >=1, L-b(5-1/d) in [0,1); min L/b =", mn)
for b in (1, 2, 3, 10, 12, 14, 16, 100, 10**6):
    a = int(floor(mpf(b) / d)); print("  b=%d a=%d L=%d L/b=%.6f" % (b, a, 5 * b - a, (5 * b - a) / b))
# size of b at which the explicit o(1) in the lower bound drops below .0474*p for p=1 and p=.01
def err(b):
    u = 5 * math.log2(b)
    good = float(A1) * math.sqrt(b * u) + float(A2) * u + math.log2(1 + 4 * b) + 2
    # averaged (3): D >= delta*E[H] - 2E[log2 z] - 2001 - E|S_a|  ; bound 2E log z + E|S_a| <= 2*good (crude), exceptional part negligible
    return (2 * good + 2001) / b
for target in (0.0474, 0.0474 * 0.01):
    lo, hi = 10, 10**30
    while hi / lo > 1.0001:
        mid = math.sqrt(lo * hi)
        if err(mid) > target: lo = mid
        else: hi = mid
    print("explicit error term (2*good+2001)/b falls below %.6f at b ~ %.3e" % (target, hi))
