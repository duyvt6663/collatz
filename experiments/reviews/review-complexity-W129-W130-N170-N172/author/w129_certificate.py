"""Finite certificate for four aligned parity blocks. Only integer arithmetic."""
def clear(M,c,D,K):
    # Exclude |k| <= K, |c k mod M| <= D, k != 0 (centered residue).
    r,s=M,c%M
    u,v=0,1
    while s>D:
        q,rnext=divmod(r,s)
        r,s,u,v=s,rnext,v,u-q*v
    return abs(v)>K

def batch(lo,hi,U):
    # x + 1 <= 2^U.  F=3/2.  D >= 2^U F^hi, K >= 2^U (F^2/2)^hi.
    M=1<<lo
    D=((1<<U)*3**hi)//(1<<hi)
    K=((1<<U)*9**hi)//(1<<(3*hi))
    assert D<M and (1<<U)*27**hi < (1<<(5*hi))
    # If a counts odd steps in either of the first two blocks then
    # x_2 + 1 <= 2^U F^(hi+a). We require x_2 >= 2^lo.
    bottom=0
    while (1<<U)*3**(hi+bottom)<=M*(1<<(hi+bottom)):
        bottom+=1
    c=pow(3,bottom,M)
    for a in range(bottom,hi+1):
        if not clear(M,c,D,K):
            return False,a
        c=(3*c)%M
    return True,hi+1-bottom

def test_small():
    for m in range(2,8):
        M=1<<m
        for c in range(1,M,2):
            for D in range(M//2):
                first=next(j for j in range(1,M+1) if min(j*c%M,-j*c%M)<=D)
                assert clear(M,c,D,first-1)
                assert not clear(M,c,D,first)

if __name__=="__main__":
    test_small()
    for L,H,U,step in [(768,1024,76,8),(1024,2048,100,16),(2048,4096,200,32)]:
        count=0
        for lo in range(L,H+1,step):
            ok,z=batch(lo,min(lo+step-1,H),U)
            assert ok,(lo,z)
            count+=z
        print(L,H,U,count)
