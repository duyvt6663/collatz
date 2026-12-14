# Lattice check of N159 conclusion (2): compare tilted vs untilted killed operators.
# Zero-mean lattice walk close to the Collatz log walk: steps +7u (prob 12/19), -12u (prob 7/19), u = ln2/12.
# Collatz-Wielandt bounds min/max (Kv)_k/v_k bracket the spectral radius rigorously (up to float rounding).
import math, sys
u = math.log(2)/12; pu, pd = 12/19, 7/19
Vl = pu*(7*u)**2 + pd*(12*u)**2
Jl = math.pi**2*Vl/2
def spec(W, t, tilt):
    n = int(W/u)+1
    if tilt:
        kl = math.exp(-12*u*t)*(pu*math.exp(-7*u*t) + pd*math.exp(12*u*t) - 1)
        wt = [math.exp(kl*math.exp(-t*k*u)) for k in range(n)]
    else:
        wt = [1.0]*n
    a = [wt[k]*pu for k in range(n)]; b = [wt[k]*pd for k in range(n)]
    v = [math.sin(math.pi*(k+3)/(n+5)) for k in range(n)]
    lo, hi = 0.0, 9.0
    for it in range(200000):
        w2 = [ (a[k]*v[k+7] if k+7<n else 0.0) + (b[k]*v[k-12] if k>=12 else 0.0) for k in range(n)]
        if it % 200 == 0:
            rat = [w2[k]/v[k] for k in range(n)]
            lo, hi = min(rat), max(rat)
            if hi - lo < 1e-7*(1-hi) or it > 150000: break
        s_ = max(w2); v = [x/s_ for x in w2]
    return lo, hi
for t in [1.0, 0.5]:
    for W in [10.0, 20.0, 40.0, 80.0]:
        lo0, hi0 = spec(W, t, False); lo1, hi1 = spec(W, t, True)
        r0 = -math.log(hi0)*W**2/Jl; r1 = -math.log(hi1)*W**2/Jl
        print("t=%.1f W=%3.0f: decay/J untilted %.4f, tilted %.4f, relative loss %.4f, (tW)^-1 = %.4f" % (t, W, r0, r1, 1-r1/r0, 1/(t*W)))
        sys.stdout.flush()
