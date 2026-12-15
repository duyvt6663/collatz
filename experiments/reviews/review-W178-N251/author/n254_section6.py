from fractions import Fraction as Q
from itertools import product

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

def test(bits,c):
    w=[]
    for b in bits:
        w.extend([b,1-b,1])
    x=lift(w)
    y=[x]
    for b in w:
        assert y[-1]%2==b
        y.append((3**b*y[-1]+b)//2)
    lower=min(Q(t**3*8**i,9**i) for i,t in enumerate(y))
    return max(Q((t-c)**3*8**i,27*9**i) for i,t in enumerate(y))<=lower

for c in [1,4]:
    for n in [6,8,10]:
        good=[b for b in product(range(2),repeat=n) if test(b,c)]
        print(c,n,len(good),max(sum(i!=j for i,j in zip(b,b[1:])) for b in good))
