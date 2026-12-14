# Independent check of N161's two tables (reviewer's own code, not derived from the author's script).
# Own construction of the vector f (plain power iteration, different truncation, no averaging),
# own exact verification of q f_{j+31} + r f_{j-53} <= rho e^{phi(j)} f_j and f_{j+1} <= A f_j,
# own high-precision constants (Decimal, 80 digits) for ln 2, ln 3, h, delta.
import math, sys, functools
print = functools.partial(print, flush=True)
from fractions import Fraction as F
from decimal import Decimal as Dm, getcontext
getcontext().prec = 80
LN2, LN3 = Dm(2).ln(), Dm(3).ln()
q = LN2/LN3; r = 1-q
h = -q*q.ln() - r*r.ln()
delta = 53*LN3/LN2 - 84            # = 53 log2(3/2) - 31
# rational enclosures of q, r with 1e-40 slack
qhi = F(str(q)) + F(1,10**40); rhi = F(str(r)) + F(1,10**40)
def D(x): return Dm(x.numerator)/Dm(x.denominator)
_tp = {}
def two_pow_lo(j, digits=18):      # rational lower bound for 2^(j/53): floor of the 53rd root, checked exactly
    if j in _tp: return _tp[j]
    S = 10**digits
    x = int((Dm(2)**(Dm(j)/53))*S)
    while x**53 > 2**j * S**53: x -= 1
    while (x+1)**53 <= 2**j * S**53: x += 1
    _tp[j] = F(x, S)
    return _tp[j]
def exp_lo(x, terms=40):           # lower bound for e^x, x >= 0 rational (Taylor partial sum)
    s = t = F(1)
    for m in range(1, terms):
        t = t*x/m; s += t
    return s
def phi_lo(j, lam, T):
    if T: return lam if 2**j > T**53 else F(0)
    return min(F(1), lam*two_pow_lo(j))
def build_f(lam, T, J, iters):
    # Own construction: a few lazy (K+I) power steps, then shifted inverse iteration
    # (sigma I - K)^{-1} with sigma = Collatz-Wielandt upper bound, solved by banded LU (band 53 below, 31 above).
    qf = float(q); rf = 1-qf; lf = float(lam)
    def phif(j):
        if T: return lf if j > 53*math.log2(T) else 0.0
        return min(1.0, lf*2**(j/53))
    w = [math.exp(-phif(j)) for j in range(J+1)]
    def K(f): return [w[j]*(qf*f[min(j+31,J)] + (rf*f[j-53] if j>=53 else 0.0)) for j in range(J+1)]
    f = [1.0]*(J+1)
    for _ in range(iters):
        g = [a+b for a,b in zip(K(f), f)]; m = max(g); f = [x/m for x in g]
    for rnd in range(12):
        Kf = K(f); sigma = max(a/b for a,b in zip(Kf, f))*(1+1e-12)
        # dense-in-band storage: row j holds columns j-53..j+31
        rows = []
        for j in range(J+1):
            row = {j: sigma}
            c = min(j+31, J); row[c] = row.get(c, 0.0) - w[j]*qf
            if j >= 53: row[j-53] = row.get(j-53, 0.0) - w[j]*rf
            rows.append(row)
        b = f[:]
        for k in range(J+1):                      # Gaussian elimination, no pivoting (M-matrix)
            piv = rows[k][k]
            for i in range(k+1, min(k+54, J+1)):
                if k in rows[i]:
                    fac = rows[i].pop(k)/piv
                    for c, val in rows[k].items():
                        if c > k: rows[i][c] = rows[i].get(c, 0.0) - fac*val
                    b[i] -= fac*b[k]
        x = [0.0]*(J+1)
        for k in range(J, -1, -1):
            s_ = b[k] - sum(val*x[c] for c, val in rows[k].items() if c > k)
            x[k] = s_/rows[k][k]
        m = max(x); f = [max(v/m, 1e-300) for v in x]
    return f
def certify(P, lam, T, J, iters):
    ff = build_f(lam, T, J, iters)
    f = [F(x) for x in ff]                       # exact dyadic rationals of the float vector
    assert min(f) > 0
    A = max(max(f[j+1]/f[j] for j in range(J)), F(1))
    rho = F(0)
    for j in range(J+54):                        # rows beyond J+53 repeat row J+53 with phi no smaller
        fj = f[min(j,J)]; u = f[min(j+31,J)]; v = f[min(j-53,J)] if j>=53 else F(0)
        e = exp_lo(phi_lo(j, lam, T))
        rho = max(rho, (qhi*u + rhi*v)/(e*fj))
    # bound = (ln2/P - h - ln rho - delta q ln A)/lam, evaluated at 80 digits, 1e-30 safety
    val = (LN2/D(P) - h - D(rho).ln() - delta*q*D(A).ln())/D(lam) - Dm(10)**-30
    return float(val), float(rho), float(A)
rows1 = [(F(106,100),F(1,10**8),F(78000),2200),(F(110,100),F(3,10**4),F(41),1500),(F(115,100),F(3,10**3),F(115,10),1300),
         (F(120,100),F(1,100),F(698,100),1200),(F(130,100),F(32,1000),F(44,10),1100),(F(140,100),F(6,100),F(353,100),1100),
         (F(150,100),F(95,1000),F(308,100),1000),(F(160,100),F(14,100),F(269,100),1000)]
rows2 = [(F(106,100),6,F(7,100),F(92,100)),(F(110,100),6,F(11,100),F(70,100)),(F(115,100),6,F(16,100),F(50,100)),
         (F(120,100),6,F(22,100),F(36,100)),(F(130,100),6,F(22,100),F(16,100)),(F(140,100),6,F(55,100),F(10,100)),
         (F(110,100),100,F(10,100),F(8,100)),(F(106,100),10000,F(2,100),F(21,100))]
print("h =", float(h), " delta =", float(delta), " q =", float(q))
ITERS = int(sys.argv[1]) if len(sys.argv) > 1 else 300
ok = True
# The truncated eigenvector keeps decaying past the point where phi saturates, and with a long
# truncation the constant-extension rows just above J become binding. Any valid f certifies,
# so try three truncation points of my own and keep the best certified bound.
def best(P, lam, T, Js):
    return max((certify(P, lam, T, J, ITERS) + (J,) for J in Js), key=lambda t: t[0])
for P, lam, goal, _ in rows1:
    J0 = 53*math.ceil(math.log2(1/float(lam)))
    val, rho, A, J = best(P, lam, 0, [J0+300, J0+500, J0+700])
    good = val > goal; ok &= good
    print("clipped P=%.2f lam=%g J=%d rho=%.6f A=%.4f bound=%.5f claimed>%s %s" % (P, lam, J, rho, A, val, goal, "OK" if good else "FAIL"))
for P, T, lam, goal in rows2:
    J0 = 53*math.ceil(math.log2(T))
    val, rho, A, J = best(P, lam, T, [J0+1200, J0+1500, J0+1600])
    good = val > goal; ok &= good
    print("fraction R>%d P=%.2f lam=%.2f J=%d rho=%.6f A=%.4f bound=%.5f claimed>%s %s" % (T, P, lam, J, rho, A, val, float(goal), "OK" if good else "FAIL"))
print("ALL ROWS", "CONFIRMED" if ok else "NOT CONFIRMED")
