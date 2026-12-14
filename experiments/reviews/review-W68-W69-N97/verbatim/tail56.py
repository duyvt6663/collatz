from bisect import bisect_right

def digits(u,n):
    s=''
    for _ in range(n):
        d=(-u)%8
        if d>1 or (d==0 and s.endswith('A')):return None
        s+='AB'[d]
        u=(9*u+d)//8
    return s

def brute(n):
    # Every extra base-eight digit gives exactly one lift per allowed choice.
    def visit(x,j,prev):
        if j==n:
            yield x or 8**n
            return
        v=x
        for _ in range(j):v=(9*v+7)//8
        for d in (0,1):
            if prev==d==0:continue
            h=(-v-d)%8
            yield from visit(x+h*8**j,j+1,d)
    return min(visit(0,0,1))

def minimum(n):
    assert n>=1
    M=8**n
    w=[(-8**i*pow(9,-i-1,M))%M for i in range(n)]
    def sums(j,stop,step,value,last):
        if j==stop:
            yield value,last
            return
        if last:yield from sums(j+step,stop,step,value,0)
        yield from sums(j+step,stop,step,(value+w[j])%M,1)
    h=n//2
    right=[[],[]]
    for v,d in sums(n-1,h-1,-1,0,1):right[d].append(v)
    for pool in right:pool.sort()
    best=M
    for u,last in sums(0,h,1,0,1):
        for first in (0,1):
            if not (first or last):continue
            pool=right[first]
            i=bisect_right(pool,M-u)
            if i<len(pool):best=min(best,u+pool[i]-M)
            i=bisect_right(pool,-u)
            if i<len(pool):best=min(best,u+pool[i])
    return best

if __name__=='__main__':
    for n in (12,24,36,48,56):
        x=minimum(n)
        print(n,x,digits(x,n),digits(x,n+1),flush=True)
