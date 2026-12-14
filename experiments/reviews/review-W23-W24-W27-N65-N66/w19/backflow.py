"""Count suffixes using raw budgets. No adjusted-cost pruning."""
from fractions import Fraction as F
from cycle_flow import verify


def backwards(z,w,p,q,n,T,cap,indicator=False):
    phi = [0]
    while phi[-1] < T:
        phi.append(min(T,phi[-1]+(1 if indicator else int(64*(1-F(1,2**len(phi)))))))
    top = len(phi)-2
    phi += [T]*n
    width = F(cap*2**60,q)*(F(69315,100000)*(w-z)*(1+F(w,q))+12)
    turns = [(z+j*p)//q for j in range(n+1)]
    # Index k denotes remaining raw budget k-T. Lower budgets contribute zero.
    suffix = []
    for H in range(top+turns[n]-n+1):
        slots = 1+width//2**(turns[n]+1-H)
        suffix.append([max(0,k-T+phi[H])*((2*slots+2)//3) for k in range(2*T+1)])
    for j in range(n,0,-1):
        x = F(69315*(w+j*p-q*turns[j]),100000*q)
        taylor = 1
        for i in range(5,0,-1):
            taylor = 1-x*taylor/i
        price = max(64,F(int(2**23*taylor),65536))
        prefix = [0]*(2*T+1)
        rows = []
        for H,row in enumerate(suffix):
            fee = min(1,H) if indicator else int(price*(1-F(1,2**H)))
            shifted = [0]*fee+row
            prefix = [v+s for v,s in zip(prefix,shifted)]
            if H >= turns[j]-turns[j-1]-1:
                rows.append(prefix)
        suffix = rows
    assert len(suffix)==top+1
    return sum(row[2*T-phi[h]] for h,row in enumerate(suffix))


if __name__ == '__main__':
    verify(backwards)
