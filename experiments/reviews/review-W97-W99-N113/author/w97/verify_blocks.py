"""Check block bounds by decomposing paths into bridges between high dates."""
from blocks import F,certificate,unit

def direct(n,s,k):
    out=[0]*(n+k)
    for p in range(n+k):
        # An independent construction of the phases anchored at date p.
        phases=[F(1)]*(n+k)
        for i in range(p-1,-1,-1):
            v=2*phases[i+1]
            phases[i]=v if v<3 else v/3
        for i in range(p+1,n+k):
            v=phases[i-1]/2
            phases[i]=v if v>=1 else 3*v
        from blocks import E,B
        f=(1-E)*(1-F(n+k,3*B))
        w=[[int(-(-unit//(f*x*3**h))) for h in range(s+1)] for x in phases]
        d=[0]
        for x,y in zip(phases,phases[1:]):d.append(d[-1]+int(x<y))
        dp=[0]
        for j in range(1,n+k):
            def trough(i,t):
                fall=d[t]-d[i]
                rise=j-t-(d[j]-d[t])
                return max(0,s-min(fall,rise))
            dp.append(max(dp[i]+sum(w[t][trough(i,t)] for t in range(i,j))
                          for i in range(max(0,j-k),j)))
            out[j]=max(out[j],dp[-1])
    rate=max(F(out[i],i*unit) for i in range(n,n+k))
    return rate,max(F(out[i],unit)-rate*i for i in range(n))

for s,k,expected in [(3,2,284444845),(4,9,24590364),(5,15,15681997),
                     (6,20,18955219),(7,25,22559293)]:
    a,b,c=certificate(75,s,k)
    assert c==expected and (a,b)==direct(75,s,k)
print('Bridge verification passed')
