"""Positive coefficient prefixes of the plus map with odd multiplier p >= 3."""
from dataclasses import dataclass
from functools import lru_cache


@lru_cache(None)
def allowed(p,a):
    return (p**a).bit_length()-1


@dataclass(frozen=True)
class Row:
    odd:int
    total:int
    value:int
    room:int
    cost:int


def ledger(x,p,cap):
    assert x%2 and x>0 and p>=3 and p%2
    a=t=0
    while t<cap:
        a+=1
        y=p*x+1
        b=(y&-y).bit_length()-1
        room=allowed(p,a)-t
        yield Row(a,t,x,room,b)
        if b>room:return
        x=y>>b
        t+=b


def loss(x,p,cap):
    if not x%2:return 1 if cap>=1 else None
    for row in ledger(x,p,cap):
        if row.cost>row.room:
            t=row.total+row.room+1
            if t<=cap:return t
    return None


def records(stop,p,cap):
    n=1
    for x in range(1,stop,2):
        t=loss(x,p,cap)
        if t is None or t>n:
            yield x,t
            if t is None:return
            n=t


def boundary_counts(p,cap):
    # A whole period modulo 2^(n-1) has one input for each live word.
    counts={0:1}
    for n in range(1,cap+1):
        next_counts={}
        exposed=0
        for a,num in counts.items():
            if allowed(p,a)<n:exposed+=num
            else:next_counts[a]=next_counts.get(a,0)+num
            next_counts[a+1]=next_counts.get(a+1,0)+num
        yield n,sum(counts.values()),exposed
        counts=next_counts


if __name__=='__main__':
    for p,stop,cap in [(3,200000,256),(5,16,4096)]:
        for x,t in records(stop,p,cap):
            print(p,x,t,list(ledger(x,p,cap))[-1] if t else "censored")
