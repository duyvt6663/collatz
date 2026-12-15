def feasible(y):
    #  a^(1/d) <= b^(1/e) with positive rational a,b
    def le(p,q):
        a,b,d=p
        u,v,e=q
        return a**e * v**d <= b**e * u**d
    lo=hi=None
    for j,z in enumerate(y):
        for i in range(j):
            l,r=(z,3*y[i],j-i),(3*z,y[i],j-i)
            if not lo or le(lo,l): lo=l
            if not hi or le(r,hi): hi=r
            if not le(lo,hi): return False
    return True

def example(x):
    y=[x]
    while y[-1]!=1:
        t=y[-1]
        y.append((3*t+1)//2 if t%2 else t//2)
    n=len(y)-1
    best=[0]*(n+1)
    end=0
    for s in range(n):
        stop=max(s,end)
        while stop<n and feasible(y[s:stop+2]):
            stop+=1
        if stop>end:
            for i in range(s,stop+1):
                best[i]=max(best[i],stop-s)
            end=stop
        if end==n: break
    def count(p,q):
        return sum((1<<(q*best[i])) >= (t+1)**p for i,t in enumerate(y[:-1]))
    print(x,n,[count(p,q) for p,q in [(1,4),(1,2),(1,1),(2,1)]],flush=True)
for x in [27,4395,63728127,2**30-1]:
    example(x)
