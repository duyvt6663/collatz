# Independent recomputation of N169's constants (beta, delta, lambda, nu) and identities.
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as F
import math, random
getcontext().prec = 50
ln2, ln3 = Dc(2).ln(), Dc(3).ln()
q = ln2/ln3                      # odd probability, = log_3 2
log2 = lambda x: x.ln()/ln2
beta = -(q*log2(q) + (1-q)*log2(1-q))
delta = 1-beta
lam = (q/(1-q)).ln()/ln3         # base-3 tilt used in N169
nu = 2*delta/(2+lam)
print("q     =", q)
print("beta  =", beta)
print("delta =", delta, " (N169: 0.05004447...)")
print("lambda=", lam)
print("nu    =", nu, " (N169: 0.0402274...)")
assert abs(delta - Dc("0.05004447")) < Dc("1e-8")
assert abs(nu - Dc("0.0402274")) < Dc("1e-7")
assert delta > Dc("0.050") and nu > Dc("0.040")
# Identity: q^a (1-q)^(s-a) == 2^(-beta s) * P^lambda with P = 3^a/2^s (checked on random (s,a))
fq = float(q); fb=float(beta); fl=float(lam)
mx = 0
for _ in range(20000):
    s = random.randint(1,400); a = random.randint(0,s)
    lhs = a*math.log(fq)+(s-a)*math.log(1-fq)
    rhs = -fb*s*math.log(2) + fl*(a*math.log(3)-s*math.log(2))
    mx = max(mx, abs(lhs-rhs)/(1+abs(lhs)))
print("word-probability identity: max rel err", mx)
# Auxiliary coin: 3^-a == P^-2 * (3/4)^a (1/4)^(s-a) exactly
for s in range(0,30):
    for a in range(0,s+1):
        P = F(3**a, 2**s)
        assert F(1,3**a) == P**-2 * F(3,4)**a * F(1,4)**(s-a)
print("3^-a = P^-2 (3/4)^a (1/4)^(s-a): exact for s<30")
# Which exponents theta admit a sub-probability auxiliary coin: need 3^(theta-1)/2^theta + 2^-theta <= 1
for th in (1.0,1.5,2.0,2.01,2.5,3.0):
    print(" theta=%.2f  coin mass %.6f" % (th, 3**(th-1)/2**th + 2**-th))
# Balancing D^-2 against Y^-delta D^lambda: D = Y^(delta/(2+lam)) gives exponent 2 delta/(2+lam)
print("check balance: -2*e == -delta + lam*e for e=delta/(2+lam):", float(-2*delta/(2+lam)), float(-delta+lam*delta/(2+lam)))
# N139's tilt was base-2 (0.7736); confirm the two are the same tilt in different units
print("lambda_base2 =", (q/(1-q)).ln()/ln2, " lambda_base3*log2(3) =", lam*ln3/ln2)
# budget L = n(2+ceil(log_{9/8} n)) and its size at n = 60, 200, 1000
for n in (60,200,1000,10**6):
    L = n*(2+math.ceil(math.log(n)/math.log(9/8)))
    print(" n=%d L=%d  L/(n ln n)=%.2f" % (n, L, L/(n*math.log(n))))
# exponent margins vs log factors: when is Y^-nu * n log n < Y^-0.040 (with log base e, n=log2 Y)?
for k in (60,1000,10**4,10**5,10**6):
    n=k; val = -float(nu)*k*math.log(2) + math.log(n*math.log(n)); tgt=-0.040*k*math.log(2)
    print(" log2Y=%d: ln(Y^-nu n ln n)=%.1f vs ln(Y^-0.040)=%.1f" % (k,val,tgt))
