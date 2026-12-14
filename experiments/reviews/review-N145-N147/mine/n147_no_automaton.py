# How much of N147's bound comes from the inverse-test automaton? (referee, 14 Dec 2026)
# Same full/short bookkeeping, but with the unconstrained language V(w) = 1 + w.
from math import log
q=log(2)/log(3); p=2-1/q
H=lambda u: -u*log(u)-(1-u)*log(1-u)
for P in (1.6,1.62):
    best=(-1,None)
    x=p+1e-5
    while x<0.6 and H(x)<log(3)/P:       # min over w of ln(1+w)-x ln w equals H(x)
        lam=0
        for k in range(1,1000):
            w=k/1000; A=log(4/(1+w)); l=A/x
            if l>=log(2/w): lam=max(lam,l)
        best=max(best,(q*lam*(x-p)/(P-1),round(x,5)))
        x+=1e-4
    print('P=%.2f without the automaton: sigma >= %s' % (P, 'nothing (H(p) < ln3/P fails)' if best[0]<0 else '%.4f at x=%s' % best))
