# Checks the N152 narrow-strip survival estimate for the walk S_j = A_j ln3 - j ln2,
# increments ln(3/2) w.p. q and -ln2 w.p. r (mean 0, variance V = q r ln(3)^2).
# (a) the one-step sine inequality: sup_x (killed E f(x+Z))/f(x) on [0,W] vs 1 - pi^2 V/(2(W+2sqrt W)^2)
# (b) exact survival DP in [0,W]: decay rate * W^2 / (pi^2 V/2) -> 1, and P(survive k) <= O(sqrt W) lambda^k
import math
ln2, ln3 = math.log(2), math.log(3)
q = ln2/ln3; r = 1-q
V = q*r*ln3**2
up, dn = ln3-ln2, -ln2
print("mean increment", q*up + r*dn, " variance", q*up*up + r*dn*dn, " V", V)
print("(a) one-step sine inequality")
for W in (10, 30, 100, 300, 1000, 3000):
    s = math.sqrt(W); den = W + 2*s; th = math.pi/den
    f = lambda x: math.sin(th*(x+s))
    worst = -1e9; fmin = 1e9
    n = 20000
    for i in range(n+1):
        x = W*i/n
        fx = f(x); fmin = min(fmin, fx)
        e = 0.0
        for z, pz in ((up, q), (dn, r)):
            y = x+z
            if 0 <= y <= W: e += pz*f(y)
        worst = max(worst, e/fx)
    lam0 = 1 - math.pi**2*V/(2*den**2)
    print("  W=%5d  sup ratio=%.12f  1-pi^2V/(2(W+2sqrtW)^2)=%.12f  excess*W^2.5=%.3e  min f*sqrtW=%.3f  (1-sup)*W^2/(pi^2V/2)=%.4f" % (W, worst, lam0, (worst-lam0)*W**2.5, fmin*s, (1-worst)*W*W/(math.pi**2*V/2)))
print("(b) exact survival DP in [0,W], start at 0 and at W/3")
def survive(W, k, x0):
    # state: value v = A ln3 - j ln2 ; represent by A at step j; mass dict A->prob
    mass = {0: 1.0}; base = x0
    hist = []
    for j in range(1, k+1):
        new = {}
        for A, m in mass.items():
            for dA, p in ((1, q), (0, r)):
                v = base + (A+dA)*ln3 - j*ln2
                if 0 <= v <= W:
                    new[A+dA] = new.get(A+dA, 0.0) + m*p
        mass = new
        hist.append(sum(mass.values()))
    return hist
for W in (10, 20, 40, 80):
    rate_pred = math.pi**2*V/(2*W*W)
    k = int(12/rate_pred)
    for x0 in (0.0, W/3):
        hst = survive(W, k, x0)
        k1, k2 = k//2, k
        rate = -(math.log(hst[k2-1]) - math.log(hst[k1-1]))/(k2-k1)
        lam = 1 - math.pi**2*V/(2*(W+2*math.sqrt(W))**2)
        bound_ratio = max(hst[j-1]/(math.sqrt(W)*lam**j) for j in range(1, k+1))
        print("  W=%3d x0=%6.2f k=%6d  observed rate*W^2/(pi^2V/2)=%.4f  rate*(W+2ln2)^2/(pi^2V/2)=%.4f  max P/(sqrtW*lam^k)=%.3f" % (W, x0, k, rate/rate_pred, rate*(W+2*ln2)**2/(math.pi**2*V/2), bound_ratio))
