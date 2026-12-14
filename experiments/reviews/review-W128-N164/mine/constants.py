# Constants and scales in W128 (natural logs).
import math
q = math.log(2)/math.log(3); r = 1-q
h = -q*math.log(q) - r*math.log(r); beta = h/math.log(2); V = q*r*math.log(3)**2
print(f"q={q:.6f} r={r:.6f} h={h:.6f} beta={beta:.6f} r/q={r/q:.6f}")
eps = 1e-4
c = eps**2/(4*math.log(3)**2)
print(f"tail-lemma exponent from step 1: c = eps^2/(4 ln^2 3) = {c:.3e} (eps=1e-4)")
print(f"step 1 decay: ln[e (r/q)^4] = {1+4*math.log(r/q):.4f} per unit R (<0 needed)")
print(f"step 2 offset exponent: 1 + 4 ln 3 = {1+4*math.log(3):.4f} per unit R (<10 needed); pair count exponent 10 (+ln of (4R+1)*3)")
print(f"ratio test: ln 3 - 3 = {math.log(3)-3:.4f} (< -1 needed)")
for n in (1e8, 1e20, 1e50, 1e200):
    R = eps*math.sqrt(n*math.log(n)); D = 2e6*R*R/math.log(R)
    print(f"  n={n:.0e}: R={R:.3e}  D(R)/n={D/n:.4f}  (limit 4e6 eps^2 = {4e6*eps**2:.2f}); W126 needs R >= 2^30: {R>=2**30}")
# log-series tail in the author's script
tail = 2*(0.5)**101/(101*(1-0.25)); print(f"log-series tail bound = {tail:.3e} (< 1e-30)")
# N152 lower-envelope constant and the TV rate in the transfer
C = (27*math.pi**2*V/(8*h*beta))**(1/3); print(f"N152 constant C = {C:.4f}  (so C0 >= C for the hypothesis to be satisfiable)")
for C0 in (C, 5.0):
    R0f = (C0+2)
    for lnN in (1e30, 1e100, 1e300):
        w = lnN**(1/3); R0 = R0f*w; D = 2e6*R0*R0/math.log(R0); k = (lnN/beta + R0)/math.log(2)
        relent = beta*R0*4*D/k
        print(f"  C0={C0:.3f} lnN={lnN:.0e}: piece relative entropy beta*R0*4D/k = {relent:.3e}, Pinsker TV <= {math.sqrt(relent/2):.3e}")
    # when is the Pinsker bound below 0.1?  relent ~ beta*R0f*8e6*R0f^2*beta*ln2/(ln R0) ; solve for ln w
    const = beta*R0f*8e6*R0f**2*beta*math.log(2)
    print(f"  C0={C0:.3f}: TV bound < 0.1 needs ln((C0+2) w) > {const/0.02:.3e}, i.e. ln ln N > {3*const/0.02:.3e}")
