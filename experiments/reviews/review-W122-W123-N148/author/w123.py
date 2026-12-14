from fractions import Fraction as F
from math import prod

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def verify(seed,n):
    xs=[seed]
    for _ in range(n):xs.append(step(xs[-1]))
    inds=[i for i in range(n) if xs[i]%2]
    if not inds:return 0
    last=inds[-1]
    y=xs[n]
    prev=n
    h=0
    z=Q=F(0)
    widths={}
    for k,i in enumerate(reversed(inds),1):
        t=prev-i
        for s in range(t+1,t+5):
            v,r=divmod((y<<s)-1,3)
            if r==0 and v%3:break
        else:raise AssertionError(y)
        y=v
        h+=s-t
        z=(2**t*z+1-F(1,2**h))/3
        Q=(2**t*Q+1)/3
        assert k<=h<=4*k
        assert z==F(y,2**h)-xs[i] and Q/2<=z<Q
        assert Q==F(2**(n-i)*xs[n],3**k)-xs[i]
        widths[i]=Q
        prev=i
    assert widths[last]==F(1,3)
    left=prod(1-1/(3*widths[i]) for i in inds[:-1])
    Q0=widths[inds[0]]*2**inds[0]
    P=F(3**(len(inds)-1),2**last)
    assert left*Q0*P==F(1,3) and 3*Q0*P<1+3*xs[last]
    return len(inds)

print(sum(verify(seed,n) for seed in range(1,513) for n in (7,18,52)))
for seed,n in [(325791,21),(462751,22),(27,70),(1,200),(2**200-1,180)]:
    print(seed,n,verify(seed,n))
