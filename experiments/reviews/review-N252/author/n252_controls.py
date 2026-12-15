from itertools import product
from fractions import Fraction as F

def compose(w,sign=1):
    m,c = F(1),F(0)
    for b in w:
        m,c = 3**b*m/2,(3**b*c+sign*b)/2
    return m,c

for sign in (1,-1):
    total=commute=0
    for n in range(2,11):
        for w in product((0,1),repeat=n):
            for j in range(1,n):
                u,v=w[:j],w[j:]
                s,b=compose(u,sign)
                t,c=compose(v,sign)
                assert ((s-1)*c==(t-1)*b)==(u+v==v+u)
                commute+=int(u+v==v+u)
                total+=1
    print(sign,total,commute)

def lift(w):
    x=y=1<<len(w)
    m=1
    for j,b in enumerate(w):
        if y%2!=b:
            x+=1<<j
            y+=m
        y=(3**b*y+b)//2
        m*=3**b
    return x

U = tuple(map(int,'11010001101010'))
w = U+(1,)*104+U
h,n = len(w)-len(U),len(U)
x=lift(w)
y=[x]
for b in w:
    assert y[-1]%2==b
    y.append((3**b*y[-1]+b)//2)
assert len(set(y))==len(y)
assert y[h]>3*(x+1)*9**n
assert len({sum(w[i:i+h]) for i in range(n)})==1
def col(i,j,k):
    return ((y[j]-y[i])*(y[k+h]-y[i+h])
           ==(y[k]-y[i])*(y[j+h]-y[i+h]))
masks=set()
for i in range(n):
    for j in range(i+1,n):
        masks.add(sum(1<<k for k in range(n) if col(i,j,k)))
dp=[0]
for z in range(1,1<<n):
    dp.append(1+min(dp[z&~m] for m in masks if m&z))
print(h,n,x.bit_length(),y[h]//(x+1),dp[-1])
