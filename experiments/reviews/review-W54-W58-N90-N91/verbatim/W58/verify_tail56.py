"""Independent check via lifted endpoints at an asymmetric split."""
from bisect import bisect_left,bisect_right
from tail56 import minimum,digits

def lifts(n):
    def visit(j,r,v,first,last):
        if j==n:
            yield r,v,first,last
            return
        for d in (0,1):
            if d==last==0:continue
            a=(-d-v)%8
            yield from visit(j+1,r+(a<<(3*j)),(9*(v+a*9**j)+d)//8,d if j==0 else first,d)
    yield from visit(0,0,0,-1,-1)

def alternate(n):
    p=n//2+1
    q=n-p
    M=8**q
    inv=pow(9**p,-1,M)
    pools=[[],[]]
    for s,_,first,_ in lifts(q):pools[first].append(s*inv%M)
    for L in pools:L.sort()
    best=8**n
    for r,v,_,last in lifts(p):
        start=v*inv%M
        for first,L in enumerate(pools):
            if last==first==0:continue
            i=bisect_left(L,start) if r else bisect_right(L,start)
            h=L[i]-start if i<len(L) else L[0]+M-start
            best=min(best,r+(h<<(3*p)))
    return best

if __name__=='__main__':
    for n in range(3,21):assert alternate(n)==minimum(n)
    r=alternate(56)
    assert r==1757005233341168997617774376331015505287
    print(r,digits(r,57),digits(r,58))
