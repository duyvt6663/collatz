"""First entrance from below the least start. Exact integer and rational checks."""
from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache


def path(x,n):
    a = 0
    for _ in range(n):
        a += x % 2
        x = (3*x+1)//2 if x%2 else x//2
    return x,a


def no_short(p,J,A,z):
    assert 2**J*z >= 3**A*p and p > 1000*(J+1)
    assert 2**J*z*1000 < 1003*3**A*p
    for k in range(1,A+1):
        den = 3**k
        for r in range(k, J+1):
            top = (2**r*z)//den
            if 3*top < 2*p-1 and 3*2**r*3**(A-k) < 2*2**J:
                continue
            if top > p+J+2 and 2**r*3**(A-k) >= 2**J:
                continue
            for y in range(top-r-1, top+1):
                if y%2 and (y < p or 2**r*3**(A-k)<2**J) and path(y,r)==(z,k):
                    return (y,r,k)
    return None


def labels(p,J,A,z,bits):
    answers=[]
    for l in range(bits+1):
        r=J+l
        top=(2**r*z)//3**A
        bottom=top-(2**l*r*1003)//3000
        for x in range(bottom|1,top+1,2):
            if path(x,r)==(z,A):
                answers.append((l,x-2**l*p))
    return answers


@lru_cache(None)
def word_cost(l,D,nmax):
    # At reverse depth D record noncrossing tilt by residue. At time
    # nmax conservatively charge surviving prefixes stopped short of depth D.
    mod=3**D
    live={(0,0):1}
    hits=set()
    tilted=defaultdict(int)
    for n in range(1,nmax+1):
        nxt=defaultdict(int)
        c=pow(2,-n,mod)
        for (a,x),count in live.items():
            nxt[a,x]+=count
            y=(x+3**a*c)%mod
            if 3**(a+1)>2**(n+l):
                hits.update(range(y%3**(a+1),mod,3**(a+1)))
            elif a+1==D:
                tilted[y]+=count*3**D*4**(nmax-n)
            else:
                nxt[a+1,y]+=count
        live=nxt
    tail=sum(count*3**a for (a,x),count in live.items())
    assert tail+sum(tilted.values())<=4**nmax
    return hits,tilted,tail


def residual(arr,D,nmax,cap):
    mod=3**D
    free=set(range(mod))
    for l,z in arr:
        if l>cap:continue
        hits,_,_=word_cost(l,D,nmax)
        free={x for x in free if (2**l*x+z)%mod not in hits}
    err=Q()
    for l,z in arr:
        if l>cap:
            err+=Q(1,4**l)
            continue
        hits,tilted,tail=word_cost(l,D,nmax)
        err+=Q(tail+sum(tilted.get((2**l*x+z)%mod,0) for x in free),4**(nmax+l))
    return len(free),err


def experiment(p,J,limit=11,D=7,nmax=32,cap=5):
    z,A=path(p,J)
    found=no_short(p,J,A,z)
    if found:return ('blocked',found)
    arr=labels(p,J,A,z,limit)
    n,err=residual(arr,D,nmax,cap)
    tail=Q(1,3*4**limit)+Q(1003*(J+limit+2),6000*2**limit)
    lower = Q(n,3**D) - err - tail
    assert lower > Q({145: 823, 172: 880, 227: 286}[J], 10000)
    print(J,A,len(arr),n,err,tail,lower)
    return lower


if __name__ == "__main__":
    assert __debug__
    for p,J in (
        (2303086471572631655833236311548522010401775,145),
        (4702132308881597429268962420783611920108673445813231,172),
        (128075150086111153822364271206243516370626057461707144674351878890215,227),
    ):
        assert isinstance(experiment(p,J), Q)
