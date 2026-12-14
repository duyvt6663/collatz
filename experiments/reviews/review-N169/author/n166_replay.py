from fractions import Fraction as F
from collections import Counter
Y=184775702690
u,v=101157272571,101157272575
def forward(x,n):
    w=''
    for j in range(n):
        w+=str(x%2)
        x=(3*x+1)//2 if x%2 else x//2
        assert 3**w.count('1')>2**(j+1)
    return x,w
for x in (u,v):
    y,w=forward(x,34)
    assert y==Y and w.count('1')==22
    print(x,w)
counts=Counter()
ties=set()
def visit(y,d,t):
    assert 3**d*2**34 <= 3**22*2**t
    if d==22 and t==34:ties.add(y)
    if 24-d+t>59:return
    if d==24:
        counts[t]+=1
        return
    if y%3==0:return
    # Cost through a possible strict defeat for d<=24 is at most 37.
    # Also need the weight of paths to d=24 taking at most 59 steps.
    for k in range(1 if y%3==2 else 2,60-t-(23-d),2):
        visit(((y<<k)-1)//3,d+1,t+k)
visit(Y,0,0)
assert ties=={u,v}
print(sorted(counts.items()))
assert 3**200<2**317 and 3**317*25**200<144**200
tail=F(25,4)*3*F(2,3)**23
front=sum(F(5*n,4*3**(t-37)) for t,n in counts.items())
assert front+tail<F(4,5)
N=180
def deadline(j):
    return 33+(3**(j+2)).bit_length()
dp=counts
cost=F(0)
for j in range(1,N+1):
    threshold=deadline(j)
    cost+=F(sum(max(0,threshold-t)*v for t,v in dp.items()),3**j)
    nd=Counter()
    for t,v in dp.items():
        for z in range(max(t,threshold)+1,deadline(N)-(N-j)+1):
            nd[z]+=v
    dp=nd
rest=F(4,5)*F(24,25)**N
print(float(front),float(cost),float(tail),float(rest),float(1-cost-tail-rest))
assert cost+tail+rest<F(211,1000)
