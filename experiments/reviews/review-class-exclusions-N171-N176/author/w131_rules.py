from fractions import Fraction as F
from collections import Counter

# Coefficients in reverse time, with coefficient 1 on the newest value.
def rule(v):
    C=[F(1)]
    B=[F(1)]
    r,last,step=0,F(1),1
    for i,x in enumerate(v):
        discrepancy=sum(a*v[i-j] for j,a in enumerate(C) if j<=i)
        if not discrepancy:
            step+=1
            continue
        old=C[:]
        C.extend([F(0)]*max(0,step+len(B)-len(C)))
        for j,a in enumerate(B):
            C[step+j]-=a*discrepancy/last
        if 2*r<=i:
            r=i+1-r
            B,last,step=old,discrepancy,1
        else:
            step+=1
    assert all(not a for a in C[r+1:])
    assert all(sum(a*v[i-j] for j,a in enumerate(C[:r+1]))==0
               for i in range(r,len(v)))
    return r

def sample(x,n):
    integers=[x]
    c=[F(1)]
    for i in range(n):
        x=integers[-1]
        integers.append((3*x+1)//2 if x%2 else x//2)
        c.append(c[-1]/(3 if x%2 else 1))
        assert 2*(4*integers[-1]+1)*c[-1]-(4*x+1)*c[-2]==c[-2]
    return integers,c

def full_rank(c,r):
    # A modular inverse at every pivot certifies a nonzero rational determinant.
    m=1000000007
    v=[int(z.numerator)*pow(z.denominator,-1,m)%m for z in c]
    rows=[v[i:i+r] for i in range(r)]
    for j,row in enumerate(rows):
        t=next(t for t in range(j,r) if rows[t][j])
        rows[t],rows[j]=rows[j],rows[t]
        inv=pow(rows[j][j],-1,m)
        for t in range(j+1,r):
            a=rows[t][j]*inv%m
            for k in range(j,r):
                rows[t][k]=(rows[t][k]-a*rows[j][k])%m

def check(x,n):
    integers,c=sample(x,n)
    r=rule(c)
    full_rank(c,r)
    if 2**n>4*(x+1)*6**(2*r)*(2*r+1)**2*3**(2*r):
        assert max(integers)+1<=(2*r+1)**2*3**(4*r)
    if 2*n>=r*(r+1) and 2**n>(4*x+1)*12**r:
        # Only for these small tests. The theorem alone need not show a repeat by n.
        assert integers[r-1] in integers[r:]
        assert integers[r:].index(integers[r-1])+1<=2**(r-1)
    return r

if __name__=='__main__':
    for n in (16,32,64):
        for x in (2**n-1,2**n,1,2,3,27):
            print(n,x,check(x,n))
    for b in (16,32,64):
        n=(2316*b+999)//1000
        # Stratified over each bit length. No random-model inference.
        starts=[2**(b-1)+j*2**(b-8)+(j*37+1)%251 for j in range(128)]
        hist=Counter(check(x,n) for x in starts)
        print(b,n,sorted(hist.items()))
