"""Control for (4) and (5). Enumerate reverse parents and compare actual heights."""
from fractions import Fraction as F
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent / 'low'))
from parents import label, root, next_odd, forward, inverse

assert __debug__
p,v,J,m=495,639,88,5
z,A=label(p,J)
assert label(v,J-m)==(z,A)
X=F(2**(J-m)*z,3**A*p)
d=next(i for i in range(J) if label(p,i)[0]<=2)
N=(J-d-1)//2
xs,ts,js,gs=[],[],[],[]
y,t=v,0
for _ in range(A):
    g,j=root(y)
    xs.append(y)
    js.append(j)
    gs.append(g)
    ts.append(t)
    y,h=next_odd(y)
    t+=h
assert A-N>=7
count=0
for q in range(5):
    previous=set()
    wins=0
    for n in range(N+1):
        cost=ts[n+q]+js[n+q]-ts[n]-js[n]
        seen=set()
        for a,s in inverse(gs[n+q],q,cost+6):
            assert a not in previous and a not in seen
            seen.add(a)
            upper=X*3**n*F(2)**(s-ts[n+q]-js[n+q])
            assert a+F(2,3)<=upper*p
            if upper**3<=9:
                assert a**3<9*p**3
                wins+=1
            u=a
            steps=0
            for _ in range(q):
                u,l=forward(u)
                steps+=l
            assert u==gs[n+q] and steps==s
            count+=1
        assert gs[n] in seen
        previous.update(seen)
    print('Price check depth',q,'distinct parents',len(previous),'passing',wins)
print('Price comparisons',count)
