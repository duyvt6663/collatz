# Recompute N147's numbers in 50-digit arithmetic (referee, 14 Dec 2026).
# V values: true growth rates from n147_automaton.py (CAP=150) and the author's rational upper bounds.
from decimal import Decimal as Dm, getcontext
getcontext().prec=50
ln=lambda x: Dm(x).ln()
L2,L3=ln(2),ln(3); q=L2/L3; p=2-1/q; r=1-p
Vtrue={'0.8':Dm('1.798660760'),'0.7':Dm('1.697823879'),'0.1':Dm('1.036340902'),'0.08':Dm('1.018739586'),'0.695':Dm('1.692768218')}
Vauth={'0.8':Dm('1.798660761'),'0.7':Dm('1.697823879'),'0.1':Dm('1.036349385'),'0.08':Dm('1.018748465'),'0.695':None}
print('p = %.9f, ln3/H(p) = %.6f' % (p, L3/(-p*p.ln()-r*r.ln())))
for P,x,wf,ws,claim in [('1.60','0.44630','0.8','0.1','0.09948'),('1.62','0.41721','0.7','0.08','0.00724')]:
    P=Dm(P); x=Dm(x)
    for name,V in (('true V',Vtrue),('author V',Vauth)):
        cost=ln(V[wf])-x*ln(wf)
        lam=ln(4/V[ws])/x; need=ln(2/Dm(ws))
        rate=q*lam*(x-p)/(P-1)
        print('P=%s %-8s: ln3/P - cost = %.3e (>0), lambda - ln(2/w) = %.4f (>0), sigma >= %.6f (claim > %s)' % (P,name,L3/P-cost,lam-need,rate,claim))
# zero-entropy row
P=Dm('1.7'); x=Dm('0.51055'); t=Dm('0.63'); Z=1+t+t*t+t**3
cost=x*Z.ln()-(1-x)*t.ln(); lam=2*L2/x
print('P=1.70 zero-entropy: ln3/P - cost = %.3e, tZ = %.4f (>1), lambda - ln8 = %.4f, sigma >= %.6f (claim > 0.23370)' % (L3/P-cost, t*Z, lam-3*L2, q*lam*(x-p)/(P-1)))
# best x for the zero-entropy row (the claim uses one admissible x); scan for comparison
best=max(((q*(2*L2/xx)*(xx-p)/(P-1)),xx) for xx in [Dm(k)/100000 for k in range(42000,60000,5)]
         if xx*Z.ln()-(1-xx)*t.ln() < L3/P)
print('  (with t=0.63 the best admissible x on a 5e-5 grid gives sigma >= %.6f at x=%s)' % best)
# P > 1.6218 at sigma = 0
H=ln(Vtrue['0.695'])-p*ln('0.695')
print('h_g <= ln V(0.695) - p ln 0.695 = %.6f (claim < 0.67738); P > ln3/that = %.6f (claim 1.6218)' % (H, L3/H))
# merger-record entropy at sigma = 0, P = 1.7, via K* (N145 weights)
G=-p*ln('0.331')-r*ln('0.800534')
print('h_C >= 2(ln3/1.7 - G)/r = %.6f (claim > 0.19564); N140 had 0.123' % (2*(L3/Dm('1.7')-G)/r))
# N140 comparison values
Hp=-p*p.ln()-r*r.ln()
print('N140 at P=1.6: sigma >= q(ln3/1.6 - H(p)) = %.6f' % (q*(L3/Dm('1.6')-Hp)))
