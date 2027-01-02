from math import log2

def T(x):
    return (3*x+1)//2 if x&1 else x//2

def rep(x):
    q,b=x+1,0
    while q%2==0:
        q//=2
        b+=1
    return b and pow(3,b,4)*q%4==3

def step(x,e):
    numerator=(1<<e)*(3*x+1+e%2)-7
    assert numerator%9==0
    return numerator//9

def paths(y,n,cost=0):
    if cost<0: return y,[]
    if cost>=n:return
    t=y%3
    for e in (3-t,4+t):
        z=step(y,e)
        assert rep(z)
        p=paths(z,n-1,cost+e-2)
        if p:
            w,l=p
            return w,[e]+l

def route(y):
    clock=0
    occ=0
    while y!=1:
        clock+=1
        occ+=y&1
        y=T(y)
        assert clock<100000
    return clock,occ

if __name__=='__main__':
    x=1
    s=n=0
    print('blocks rank time input first_age first_rank')
    for b in range(1,33):
        for i in range(1,32):
            q=paths(x,i)
            if q:break
        assert q
        x,l=q
        n+=len(l)
        s+=sum(l)
        assert b<=n<=31*b and s<=2*n-b
        r,k=route(x)
        assert s+4-r==2*(n+2-k)>=0
        print(b,n,s,x,r,k)
