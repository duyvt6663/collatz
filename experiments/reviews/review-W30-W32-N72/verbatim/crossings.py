"""Odd Collatz trajectories recorded at persistent upward crossings."""
from functools import cache


def step(x,sign=1):
    return (3*x+sign)//2 if x%2 else x//2


def odd(x,sign=1):
    v=3*x+sign
    return v//(v&-v)


def label(x,sign=1):
    """Is this odd input a retained crossing at its own upper power of two?"""
    k=x.bit_length()
    B=1<<k
    if x<=1 or not x%2 or odd(x,sign)<=B:
        return False
    for _ in range(k):
        x=step(x,sign)
        if x<=B//2:
            return False
    return True


def jump(x):
    """Follow at least one odd move to the next crossing or 1."""
    assert x>1 and x%2
    level=x.bit_length()+int(label(x))
    bound=3**level
    budget=1+sum(3*j+1 for j in range(2,level+1))
    count=0
    while True:
        x=odd(x)
        count+=1
        if count>budget or x>=bound:
            raise ArithmeticError("crossing bound failed")
        if x==1 or label(x):
            assert x.bit_length()<=level
            return x,count


def compact(x):
    """For finite experiments only. Stop on repetition or at the test limit."""
    seq=[x]
    seen={x}
    while x!=1:
        x,count=jump(x)
        seq.append(x)
        if x in seen or len(seq)>10000:
            raise ArithmeticError("unresolved orbit")
        seen.add(x)
    return seq


def flat(values,sign):
    K=len(values)
    M,U=min(values),max(values)
    assert len(set(values))==K and U<2*M
    L=0
    for i,x in enumerate(values):
        assert x%2 and x>0 and odd(x,sign)==values[(i+1)%K]
        y=3*x+sign
        L+=(y&-y).bit_length()-1
    return (2**L-3**K,2*M-U)


def ports(k):
    B=1<<k
    for x in range((2*B//3)|1,B,2):
        if odd(x)>B:
            yield x


def census(k):
    starts=list(ports(k))
    live=[x for x in starts if label(x)]
    up=same=down=0
    tallest=0
    for x in live:
        y,cost=jump(x)
        h=y.bit_length()
        up+=h>k
        same+=h==k
        down+=h<k
        tallest=max(tallest,cost)
    return len(starts),len(live),up,same,down,tallest


def frontier(k):
    """First-hit labels at each higher level, including all intermediate dips."""
    live={x for x in ports(k) if label(x)}
    start=k
    sizes=[len(live)]
    @cache
    def edge(x):
        return jump(x)[0]
    while live:
        if k>start+100:
            raise ArithmeticError("unresolved chain")
        arrivals=set()
        for x in live:
            seen=set()
            while x>1 and x.bit_length()<=k:
                if x in seen:
                    raise ArithmeticError("closed component")
                seen.add(x)
                x=edge(x)
            if x>1:
                assert x.bit_length()==k+1
                arrivals.add(x)
        live=arrivals
        k+=1
        sizes.append(len(live))
    return sizes,edge.cache_info().currsize


if __name__=='__main__':
    for k in (5,8,10,12,14,16,18,20):
        print(k,census(k),frontier(k),flush=True)
    for start in (7,27,31,703,837799):
        print(start,compact(start))
