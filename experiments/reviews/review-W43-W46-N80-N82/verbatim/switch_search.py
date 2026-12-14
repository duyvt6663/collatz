"""Exact search for n blocks of type 110 or 101 with an odd endpoint."""
from bisect import bisect_left, bisect_right


def sums(coeffs,M):
    out=[0]
    for c in coeffs:
        out+=[(v+c)%M for v in out]
    return out


def survivors(k,n):
    # x = 2*z-5, 0 < x < 2^k, hence 3 <= z <= 2^(k-1)+2.
    M=8**n
    upper=(1<<(k-1))+2
    if M<=upper:
        raise ValueError("choose a longer word")
    a=[(-8**j*pow(9,-1-j,M))%M for j in range(n)]
    m=n//2
    right=sorted(sums(a[m:],M))
    for left in sums(a[:m],M):
        for extra in (0,M):
            lo=bisect_left(right,3-left+extra)
            hi=bisect_right(right,upper-left+extra)
            for i in range(lo,hi):
                yield 2*(left+right[i]-extra)-5


def replay(x):
    word=''
    while x%2:
        block=''
        for _ in range(3):
            block+=str(x%2)
            x=(3*x+1)//2 if x%2 else x//2
        if block not in ('101','110') or x%2==0:
            break
        word+='A' if block=='110' else 'B'
    return word


def next_three(x):
    word=''
    for _ in range(3):
        word+=str(x%2)
        x=(3*x+1)//2 if x%2 else x//2
    return word


def after(x,t):
    for _ in range(t):
        x=(3*x+1)//2 if x%2 else x//2
    return x


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    found=sorted(survivors(80,38))
    print("total",len(found))
    for x in found:
        word=replay(x)
        assert len(word)>=38
        y=after(x,3*len(word))
        print(x,len(word),word,next_three(y),after(y,3)%2)
