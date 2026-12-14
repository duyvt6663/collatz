"""Verify the local j-step obstruction, with no global reachability claim."""
from itertools import product,combinations,combinations_with_replacement
from math import ceil,log2,comb
from collections import Counter
c=log2(1.5)
rho=c*c/(1+2*c)

def blocks(b):
    E=(3**b).bit_length()-1-b
    p=round(b*rho)
    for parity in combinations(range(b),E-2*p):
        for pairs in combinations_with_replacement(range(b),p):
            values=[int(i in parity)+2*pairs.count(i) for i in range(b)]
            if all((1<<(i+sum(values[:i])))<=3**i for i in range(1,b+1)):
                yield tuple(values)

def build(k,j,word):
    B=1<<k
    L=B<<j
    y=0
    for e in reversed(word):
        y=(3*y+1)*pow(2,-1-e,3**len(word))%3**len(word)
    m=3**len(word)
    # CRT, then allow any of the three lifts to enforce coprimality at the cut
    x=L+B-1
    x+=B*((y-x)*pow(B,-1,m)%m)
    for u in [x,x+m*B,x+2*m*B]:
        v=u
        for e in word:
            assert ((v<<(1+e))-1)%3==0
            v=((v<<(1+e))-1)//3
        if v%3:break
    assert v%3 and u<2*L
    for _ in range(2):
        e=int(v%3==1)
        w=((v<<(1+e))-1)//3
        if w%3==0:
            w=4*w+1
            e+=2
        word=word+(e,)
        v=w
    q=len(word)
    assert 3**(q-1)<1<<j<=3**q
    v <<= j-q-sum(word)
    for i in range(j+k+1):
        assert v%3 and v>B
        if i<j: assert v<=u
        elif i==j: assert v==u
        else: assert v>u
        v=(3*v+1)//2 if v%2 else v//2
    return u,sum(e//2 for e in word)

if __name__=='__main__':
    for k,j,b in [(6,31,8),(6,44,8),(29,44,8),(29,50,10)]:
        q=ceil(j/log2(3))
        assert (q-12)%b==0
        options=list(blocks(b))
        endpoints=Counter()
        pairs=Counter()
        for digits in product(options,repeat=(q-12)//b):
            u,p=build(k,j,(0,)*10+sum(digits,()))
            endpoints[u]+=1
            pairs[p]+=1
        print(k,j,q,b,len(options),sum(pairs.values()),len(endpoints),max(endpoints.values()),pairs)
