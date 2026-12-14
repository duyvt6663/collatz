"""Exact inversion for a future shortcut parity word after a strict excursion."""
from crossings import step


def word(x,n):
    w=0
    for j in range(n):
        w|=(x&1)<<j
        x=step(x)
    return w


def lift(w,n):
    """First parity is the low bit. Extend an inverse by one bit at a time."""
    x=y=0
    p=1
    for i in range(n):
        if (y^(w>>i))&1:
            x+=1<<i
            y+=p
        if y&1:p*=3
        y=step(y)
    return x


def cut(k,s):
    return min(k, len_base3(1<<s)-1)


def len_base3(x):
    n=0
    while x:
        x//=3
        n+=1
    return n


def starts(k,y):
    B=1<<k
    if not B<y<3**k:return
    p=1
    while 2*p<=y:p*=3
    if 3*y<=2*p:return
    lo=max(2*B//3+1,(3*B*y-(k+1)*p)//(3*p)+1)
    hi=min(B-1,(B*y-1)//p)
    for x in range(lo+(3-lo)%4,hi+1,4):
        v=x
        for _ in range(k):
            v=step(v)
            if v<=B:break
        else:
            if v==y:yield x


def endpoints(k,s,r):
    b=cut(k,s)
    m=k-b
    mod=1<<s
    assert k>=2 and 0<=r<mod
    for v in range(1<<m):
        z=v
        p=1
        for _ in range(m):
            if z&1:p*=3
            z=step(z)
        t=((r-z)*pow(p,-1,mod))%mod
        u=v+(t<<m)
        if u>=3**b<<m or (b and u<=1<<k):continue
        yield z+p*t


def routes(k,s,r):
    for y in set(endpoints(k,s,r)):
        for x in starts(k,y):
            yield x,y


if __name__=='__main__':
    k=29
    w='11011101110101111111011111111111111'
    for s in (14,20,24,29,32,35):
        r=lift(int(w[:s][::-1],2),s)
        hits=sorted(routes(k,s,r))
        print(s,r,1<<(k-cut(k,s)),len(set(endpoints(k,s,r))),len(hits),hits[:2])
