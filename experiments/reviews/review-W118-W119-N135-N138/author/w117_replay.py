from fractions import Fraction as F
from math import comb
B,N,A=2075<<60,217976794617,137528045312

def log_lower(x):
    u=F(x-1,x+1)
    return 2*sum(u**j/j for j in range(1,221,2))
assert 2*F(1,2)**221/(1-F(1,4))<F(1,10**60)
assert 3*B*(N*log_lower(2)-A*(log_lower(3)+F(1,10**60)))>6449588823
q=130000000
assert A>=10*q and N-A>=3*q
score=F(483,10)*(2*q-1)+F(17,100)*(3*q-1)
assert score>12600000000 and (10*q-1)//65==19999999

def inverse_test(r):
    bits=[1]*9+[0,1,0,0]
    bits*=r
    n=len(bits)
    c=0
    for i,b in enumerate(bits):
        c=(3*c+2**i if b else c)
    x=((2**n-c)*pow(3,-sum(bits),2**(n+1)))%2**(n+1)
    for b in bits:
        assert x%2==b
        x=(3*x+1)//2 if b else x//2
    assert x%2==1
    current={x:0}
    actual=0
    d=[]
    for b in bits[::-1]:
        nxt={2*z:v for z,v in current.items()}
        nxt.update({(2*z-1)//3:v+1 for z,v in current.items() if z%3==2})
        current=nxt
        actual+=b
        d.append(max(current.values())-actual)
    assert d==[1,1]+[0]*11+([1,1,0,1]+[0]*9)*(r-1)
for r in range(1,4):
    inverse_test(r)

def leakage(Z):
    total=F(0)
    for m in range(65):
        for k in range(m+1):
            L=max(B, (Z*2**k*3**m+4**(m+1)-1)//4**(m+1))
            if L<73*B:
                count=1+(73*B-1-L)//(2*3**m)
                total+=F(comb(m,k)*count*B,L)
    return total

R=1-F(2**102,3**65)
D=1-F(N,3*B)
C=F(1146305826124599,2**20)
def reciprocal(i):
    p=F(3)**i
    while p<1:p*=2
    while p>=2:p/=2
    return 1/p
G=max(sum(reciprocal(j-i) for j in range(65)) for i in range(65))/(1-F(65,3*B))
h=R*G/(65*27*D)
assert F(7,512)<=h and 1<=73*h and R>F(1,2)
J=R*6449588823-C-(A+65)*h-65
assert G<F(47404,1000) and J>295460962
assert leakage(2**99)<4127262
for e in (97,98,99):
    budget=J-leakage(2**e)
    print(e, float(budget), budget//G+1, budget//(2*G)+1)
assert budget>291333700 and budget>6145837*G
assert budget>3072918*2*G
