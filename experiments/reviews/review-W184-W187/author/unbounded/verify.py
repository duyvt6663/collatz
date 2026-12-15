"""Numerical checks for the three-place product and an abstract obstruction."""
from itertools import combinations, product
from math import log, sqrt

def starts(w):
    n = len(w)
    d = 8**n
    V = sum(b * 8**j * 9**(n - 1 - j) for j, b in enumerate(w))
    z = (-V*pow(9**n, -1, d)) % d or d
    out = [z]
    for b in w:
        u = 9*out[-1]+b
        assert u % 8 == 0
        out.append(u//8)
    return out

def check(w):
    z = starts(w)
    cuts = [0] + [i for i in range(1,len(w)) if w[i]!=w[i-1]] + [len(w)]
    runs = list(zip(cuts,cuts[1:]))
    nchecks = 0
    for k in range(1, min(4,len(runs))+1):
        for selected in combinations(runs,k):
            nchecks += 1
            s = selected[0][0]
            N = selected[-1][1]
            S = sum(v-u for u,v in selected)
            A = z[s]+w[s]
            X = [A*9**(N-s)]
            residual = A
            for (u,e),(a,b) in zip(selected,selected[1:]):
                P = sum((w[i]-w[i-1])*8**(i-e)*9**(a-i) for i in range(e,a+1))
                assert 9**(a-e) <= 9*abs(P) <= 9*9**(a-e)
                X.append(P*8**(e-s)*9**(N-a))
                assert abs(X[-1])*9**(e-u)<=9*abs(X[-2])*8**(e-u)
                residual *= abs(P)
            assert sum(X) == (z[N]+w[N-1])*8**(N-s)
            assert residual*8**s*9**S <= (z[0]+1)*9**N
    return nchecks

if __name__=='__main__':
    print("Checked selections",sum(check(w) for n in range(1,11) for w in product((0,1),repeat=n)))
    t=log(9/8,9)
    rho=1+1/sqrt(1-t)
    minimum=(1-sqrt(1-t))/2
    print("tau", t, "R",rho,"target", minimum)
    # Floating point check of the abstract schedule, not the proof.
    S=previous=old_end=0
    for i in range(1,41):
        h=int(rho**i)
        S+=h
        end=int(S/t)+1
        assert end-h-old_end>2
        if i in (10,20,30,40):
            print(i,previous/(end-h+previous))
        previous=h
        old_end=end
