import math
from fractions import Fraction as F

def ln(x):
    a=(x-1)/(x+1)
    assert abs(a)<=F(1,2)
    return 2*sum(a**j/j for j in range(1,161,2))
l2,l3=ln(F(2)),ln(F(3))
qu=F(630930,10**6)
ql=F(630929,10**6)
eu=F(3013,10**6)
tiny=F(1,10**12)
assert ql+tiny<l2/l3<qu-tiny
assert tiny<53*l3/l2-84<eu-tiny
hmax=-ql*ln(ql)-(1-ql)*ln(1-ql)+tiny

# Floating point proposal only
def proposal(L,n,T):
    J=53*math.ceil(math.log2(T))+1400 if T else 53*math.ceil(math.log2(2000/L))
    q=math.log(2)/math.log(3)
    def phi(j):
        if T: return L if 2**j>T**53 else 0
        return min(1,L*2**(j/53))
    c=[q*math.exp(-phi(j)) for j in range(J+1)]
    d=[w*(1-q)/q for w in c]
    f=[1.]*(J+1)
    G=[0.]*(J+1)
    for i in range(n):
        v=[max(1e-11 if T else 1e-20,x*u+y*w) for x,y,u,w in zip(c,d,f[31:]+[f[-1]]*31,[0]*53+f)]
        m=max(v)
        f=[x/m for x in v]
        if i>=n-84:G=[x+math.log(y) for x,y in zip(G,f)]
    return [round(10**34*math.exp(z/84)) for z in G]

def check(P,L,goal,n,T=0):
    f=proposal(float(L),n,T)
    assert min(f)>0
    A=max(F(y,x) for x,y in zip(f,f[1:]))
    assert A>=1
    scale=10**24
    R=F(0)
    for j,z in enumerate(f+[f[-1]]*53):
        u=f[min(j+31,len(f)-1)]
        v=f[j-53] if j>=53 else 0
        t=int(10**12*2**(j/53)*(1-1e-13))
        assert 0<t and t**53<=2**j*10**636
        x=min(int(scale*L*t/10**12),scale)
        if T: x=int(scale*L) if 2**j>T**53 else 0
        s=a=scale
        for m in range(1,120):
            a=a*x//(m*scale)
            s+=a
        R=max(R,(qu*u+(1-ql)*v)*scale/(s*z))
    # Remaining rows have identical vector entries and no larger weights.
    lower=(l2/P-hmax-ln(R)-eu*qu*ln(A))/L
    print(T,float(P),float(L),len(f),float(R),float(A),float(lower))
    assert lower>goal+tiny

for P,den,num,g,n in [(106,10**8,1,78000,1800),(110,10000,3,41,800),
 (115,1000,3,11.5,500),(120,100,1,6.98,400),(130,1000,32,4.4,400),
 (140,100,6,3.53,400),(150,1000,95,3.08,400),(160,100,14,2.69,400)]:
    check(F(P,100), F(num,den), F(str(g)), n)

for P,T,l,g in [(106,6,7,92),(110,6,11,70),(115,6,16,50),
                (120,6,22,36),(130,6,22,16),(140,6,55,10),
                (110,100,10,8),(106,10000,2,21)]:
    check(F(P,100),F(l,100),F(g,100),1200,T)
