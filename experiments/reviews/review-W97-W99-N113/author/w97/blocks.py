from horizon import *
N,A=P+R,Q+S
E=F(N,3*B)
Z=4*B*(N*L-A*m)
unit=10**10
def wtable(n,s):
    q=[F(1)]
    for _ in range(1,n):
        v=q[-1]/2
        q.append(v if v>=1 else 3*v)
    f=(1-E)*(1-F(n,3*B))
    for p in q:
        yield [[-(-unit//(f*(3**h)*v)) for h in range(s+1)] for t in q for v in [t/p if t>=p else 3*t/p]]
def certificate(n,s,k):
    worst=[0]*(n+k)
    for w in wtable(n+k,s):
        dp=[-10**25]*(s*k+1)
        dp[-1]=0
        for i in range(1,n+k):
            jump=1 if w[i][0]<w[i-1][0] else -1
            z=[-10**25]*(s*k+1)
            for level in range(s+1):
                for run in ([0] if level==s else range(1,k)):
                    v=dp[level*k+run]+w[i-1][level]
                    for m in [level,level-jump]:
                        if 0<=m<=s and (m==s or run+1<k):
                            idx=m*k+(0 if m==s else run+1)
                            z[idx]=max(z[idx],v)
            dp=z
            worst[i]=max(worst[i],dp[-1])
    rate=max(F(worst[i],i*unit) for i in range(n,n+k))
    fine=max(F(worst[i],unit)-rate*i for i in range(n))
    count=(Z-rate*N-fine-2*k-1)//(fine+2*k)+1
    print(n,s,k,rate,fine,count,flush=True)
    return rate,fine,count
if __name__=='__main__':
 for s,k in [(3,2),(4,9),(5,15),(6,20),(7,25)]:
    certificate(75,s,k)
