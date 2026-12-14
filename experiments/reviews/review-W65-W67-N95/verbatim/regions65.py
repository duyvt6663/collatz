from heapq import nlargest
from math import prod
from random import Random

def cover(flags,k):
    marks = [i for i,x in enumerate(flags) if x]
    if not marks:
        return []
    gaps = ((j-i-1,i+1,j) for i,j in zip(marks,marks[1:]) if j>i+1)
    cuts = sorted((u,v) for _,u,v in nlargest(k-1,gaps))
    return list(zip([marks[0]]+[v for u,v in cuts],[u for u,v in cuts]+[marks[-1]+1]))

def numerator(e):
    if len(e)==1:
        return e[0]
    h = len(e)//2
    return 9**(len(e)-h)*numerator(e[:h])+8**h*numerator(e[h:])

def lift(e):
    den = 9**len(e)
    bits = inv = 1
    while bits<3*len(e):
        bits = min(2*bits,3*len(e))
        inv = (inv*(2-den*inv))%(1<<bits)
    num = numerator(e)
    r = num*inv%(1<<bits)
    assert (den*r-num)%(1<<bits)==0
    return r

def periodic(words,periods):
    den = [9**p-8**p for p in periods]
    q = prod(den)
    a = 0
    n = sum(map(len,words))
    terms = []
    for w,p,d in zip(words,periods,den):
        assert w==w[:p]*(len(w)//p)
        b = a+len(w)
        h = numerator(w[:p])*(q//d)
        terms.extend([h*8**a*9**(n-a),-h*8**b*9**(n-b)])
        a = b
    return q,terms

def tail(n,clustered):
    rng = Random(65)
    e = []
    for i in range(n//4):
        q = i.bit_length()-1
        free = q>=6 and (not clustered or i%(1<<(q-6))<(q*q+63)//64)
        bit = rng.getrandbits(1)
        e.extend([1,0,bit if free else 1,0])
    return e

if __name__=='__main__':
    print('n mode discrepancies cost1 cost257 octal_length')
    for power in (14,16,18):
        n = 1<<power
        for c in (True,False):
            e = tail(n,c)
            flags = [x!=y for x,y in zip(e,e[2:])]
            costs = [sum(b-a for a,b in cover(flags,k)) for k in (1,257)]
            print(n,'clustered' if c else 'dispersed',sum(flags),*costs,(lift(e).bit_length()+2)//3,flush=True)
