# Independent numerical checks for N158 and N159 (reviewer's own code, pure Python floats).
import math
q = math.log(2)/math.log(3); r = 1-q
h = -q*math.log(q) - r*math.log(r); beta = h/math.log(2); V = q*r*math.log(3)**2
C = (27*math.pi**2*V/(8*h*beta))**(1/3); J = math.pi**2*V/(2*h); m = C/3; d = C-m
print("N158 constants: C=%.8f  beta*m=%.8f  J/d^2=%.8f" % (C, beta*m, J/d**2))
fz = lambda z: beta*z - J/(C-z)**2
grid = [ -1 + k*(C-1e-3+1)/200000 for k in range(200001)]
worst = max(fz(z) for z in grid if abs(z-m) > 1e-3)
print("max f(z) on [-1,C) away from m: %.3e (must be <0); f(m)=%.2e" % (worst, fz(m)))
print("central half of 2 sin^2: %.6f  (1/2+1/pi=%.6f)" % (sum(2*math.sin(math.pi*(0.25+0.5*(k+0.5)/100000))**2 for k in range(100000))*0.5/100000, 0.5+1/math.pi))
print("mean of 2 sin^2 law = 0.5 -> log GM = b + (m + d/2) w = b + %.6f w ; 2C/3 = %.6f" % (m+d/2, 2*C/3))
# occupation penalty: check F''/F = -pi^2 + s(phi-mu) + s^2 g'^2 by finite differences, phi(y)=y^2+cos(3y)
phi = lambda y: y*y + math.cos(3*y)
N_ = 20000
ys = [(k+0.5)/N_ for k in range(N_)]
mu = 2*sum(phi(y)*math.sin(math.pi*y)**2 for y in ys)/N_
def I(y, n=4000):
    return sum((phi(v)-mu)*math.sin(math.pi*v)**2 for v in [(k+0.5)*y/n for k in range(n)])*y/n
gp = lambda y: I(y)/math.sin(math.pi*y)**2
print("g' near ends (removable): g'(1e-3)=%.3e g'(0.5)=%.3e g'(1-1e-3)=%.3e" % (gp(1e-3), gp(0.5), gp(1-1e-3)))
def g(y, n=400):  # integral of g' from 1/2
    a, b = 0.5, y; hstep = (b-a)/n
    return sum(gp(a+(k+0.5)*hstep) for k in range(n))*hstep
s = 0.7; worst = 0
for y in [0.2, 0.37, 0.6, 0.83]:
    e = 1e-3
    Fv = lambda t: math.sin(math.pi*t)*math.exp(s*g(t))
    second = (Fv(y+e) - 2*Fv(y) + Fv(y-e))/e**2
    pred = (-math.pi**2 + s*(phi(y)-mu) + s*s*gp(y)**2)*Fv(y)
    worst = max(worst, abs(second-pred)/abs(Fv(y)))
print("F''/F identity, max abs discrepancy (finite differences): %.2e" % worst)
# N159
kap = lambda t: 2**(-t)*(q*(2/3)**t + r*2**t - 1)
print("N159: kappa(1)/(h beta) = %.5f" % (kap(1)/(h*beta)))
up, dn = math.log(1.5), -math.log(2)
print("N159 tilted test function f(z)=sin(lam(z+p)) - A e^{-tz}:")
for W in [200.0, 2000.0, 20000.0]:
    for t in [1.0, 0.3, 30/W]:
        p = math.sqrt(W/t); lam = math.pi/(W+2*p); A = math.sin(lam*(p-math.log(2)))*2**(-t)
        f = lambda z: math.sin(lam*(z+p)) - A*math.exp(-t*z)
        mm = 2**(-t)*(q*(2/3)**t + r*2**t)  # E exp(-t Z) * 2^-t ... careful below
        mEZ = q*math.exp(-t*up) + r*math.exp(-t*dn)
        zs = [dn + k*(W+up-dn)/200000 for k in range(200001)]
        neg = min(f(z) for z in zs)
        inner = min(f(z) for z in zs if 0 <= z <= W)
        Jc = math.pi**2*V/2
        worst_rel = -1e9; worst_sub = 1e9
        cutoff = 3*math.log(W*t)/t
        for z in [k*W/4000 for k in range(4001)]:
            Ef = q*f(z+up) + r*f(z+dn)          # unrestricted expectation >= killed expectation since f>=0 on overshoots
            rhs = (1 - lam**2*V/2)*f(z) - A*(mEZ-1)*math.exp(-t*z)
            worst_rel = max(worst_rel, (Ef - rhs)/f(z)*W**2)   # should be o(1)
            if z <= cutoff:
                worst_sub = min(worst_sub, A*(mEZ-1)/(kap(t)*f(z)))   # should be >= 1-o(1)
        print("  W=%7.0f t=%.4f: min f on overshoot range %.2e (>=0), min on [0,W]*W/(tp) %.3f, W^2*max rel. error %.2e, min subtraction factor below cutoff %.4f"
              % (W, t, neg, inner*W/(t*p), worst_rel, worst_sub))
# Lattice check of conclusion (2): spectral radius of the tilted killed operator.
# Lattice walk: steps +7u (prob 12/19), -12u (prob 7/19), u=ln2/12 (zero mean, close to the Collatz walk).
print("N159 (2) on a zero-mean lattice walk: -ln(spectral radius) * W^2 / (pi^2 V/2), tilt kappa_lat(t) e^{-tz}")
u = math.log(2)/12; pu, pd = 12/19, 7/19
Vl = pu*(7*u)**2 + pd*(12*u)**2
for t in [1.0, 0.5]:
    kl = math.exp(-12*u*t)*(pu*math.exp(-7*u*t) + pd*math.exp(12*u*t) - 1)
    for W in [10.0, 20.0, 40.0]:
        n = int(W/u)+1
        wt = [math.exp(kl*math.exp(-t*k*u)) for k in range(n)]
        v = [math.sin(math.pi*(k+1)/(n+1)) for k in range(n)]
        lam_est = 0
        iters = int(40*(W/u)**2/ (Vl/u**2*math.pi**2/2) ) + 2000
        for it in range(min(iters, 60000)):
            w2 = [wt[k]*((pu*v[k+7]) if k+7<n else 0.0) + wt[k]*((pd*v[k-12]) if k>=12 else 0.0) for k in range(n)]
            s_ = max(w2); v = [x/s_ for x in w2]; lam_est = s_
        print("  t=%.1f W=%4.0f: ratio %.4f ; untilted ratio would approach 1 from below as W grows" % (t, W, -math.log(lam_est)*W**2/(math.pi**2*Vl/2)))
