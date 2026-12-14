"""Reproduce the compatibility tests with integer arithmetic. Run with assertions on."""


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def order(x):
    y=x+1
    return (y & -y).bit_length()-1


def power(k):
    a=3
    while 3**a < 1<<(k+4):
        a+=1
    return a


def first(x,k,n):
    """Input preceding the first k consecutive values above 2**n. Stop at base."""
    z=1<<n
    y=x
    run=0
    seen=set()
    while (y,run) not in seen:
        seen.add((y,run))
        if not run:
            source=y
        y=step(y)
        if y<=1<<k:
            return None
        run=run+1 if y>z else 0
        if run==k:
            return source
    return None


def block(x,k,n,h):
    """Restart at the same x for each threshold, so all answers use one orbit."""
    result=[]
    for i in range(h+1):
        u=first(x,k,n+i)
        if u is None or (i==0 and u!=x):
            break
        result.append(u)
    return result


def cost(h):
    # First jump s with (3/2)^s > 2^h. Its input is at t=s-1.
    s=1
    while 3**s <= 1<<(h+s):
        s+=1
    return h+s-1


def label(n):
    return (1<<(2*n//3))*3**(n//32)


def witness(n):
    e=n//8
    q=3**((n+n//16)//32)
    return ((1<<e)//q*q << (n-e))-1


def verify(k,n):
    assert n>=k>=48
    x=witness(n)
    h=n//16
    assert 3*(1<<n)<4*(x+1)<=4*(1<<n)
    seq=block(x,k,n,h)
    assert len(seq)==h+1
    for i,u in enumerate(seq):
        assert (u+1)%label(n+i)==0 and u%3!=0
        assert u<1<<(n+i)
        if i:
            assert order(seq[i-1])-order(u) in (1,2)
    return seq


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("width and minimum discarded bits",[(h,cost(h)) for h in range(1,11)])
    print("Four-bit chain",block(15,4,4,2),"alternate",block(31,4,5,1))
    print("Mixed example",verify(48,48))
    print("Next local block",verify(48,49))
    for k in (48,64,96,128):
        count=0
        for n in range(k,513):
            count+=len(verify(k,n))
        print("k, blocks, checkpoints",k,513-k,count)
    x=479707247
    true=block(x,29,29,24)
    assert len(true)==24 and true[-1]==4306176991842799
    print("29-bit orders",[order(u) for u in true],"cutoff",power(29))
