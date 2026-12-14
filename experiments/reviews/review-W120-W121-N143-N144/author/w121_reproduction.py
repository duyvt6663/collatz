from fractions import Fraction as F
def residue(w,c):
    m=3**(len(w)+1)
    for g in w:c=(3*c+1)*pow(2**g,-1,m)%m
    return c

def can(y,n,k):
    if k==0:return True
    if y%3==0:return False
    return any(can(((y<<b)-1)//3,n-b,k-1)
               for b in range(3-y%3,n-k+2,2))

def survives(w,c):
    return not can(residue(w,c),sum(w),len(w)+1)

level={(c,()) for c in range(3)}
D,E,R={()},{()},{()}
while level:
    nxt=set()
    for c,w in level:
        if w:
            D.add(w)
            if c==2:
                suffixes=[(w[j:],2 if j==0 else 1+w[j-1]%2) for j in range(len(w))]
                if all(survives(v+(1,),a) for v,a in suffixes):
                    E.add(w)
                    if not any(can(3*residue(v,a)+2,sum(v),len(v)+2)
                               for v,a in suffixes):R.add(w)
        for g in (2,3,4):
            u=w+(g,)
            if (1+u[0]%2,u[1:]) in level and survives(u,c):
                nxt.add((c,u))
    level=nxt

assert [(len(s),max(map(sum,s))) for s in (D,E,R)]==[(842,48),(242,42),(135,40)]
for numer,d in [(5750,10),(5780,13),(5785,15)]:
    t=F(numer,10000)
    A=sum(t**sum(w) for w in D)
    Z=sum(t**(sum(w)+1) for w in R)+sum(t**(sum(w)+8) for w in E-R)
    assert Z<1
    K=A+A*A*t*(1+A*t/(1-t))
    G=A+(K-A)/(1-Z)
    r=G*t/(1-t)/2**d
    assert r<1
    C=1/(1-t)+t/(1-t)**2*G/(1-r)
    print(numer,d,float(Z),float(G),float(r),float(C))
    assert C<2**20
    assert 1+K*t/(1-t)**2<54
    if numer==5750:assert t**100000>F(1,2**79840)
    if numer==5785:assert t**10000>F(1,2**7897)
    if numer==5780:assert t**100000>F(1,2**79089)
