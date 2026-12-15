"""Exact sanity tests for discounted tails, periodic approximants and the adjacent sum map."""
from fractions import Fraction as F
from itertools import product
from math import gcd
a = F(8,9)

def tail(w):
    return sum(a**j*b for j,b in enumerate(w)) * (1-a)/(1-a**len(w))

def right(p,q):
    return (p*(1-a)*a**q+(1-a)**2*sum((1+i*p//q)*a**(i-1) for i in range(1,q)) + (1-a)**2*(p+1)*a**(q-1))/(1-a**q)

def left(p,q):
    return tail([((j+1)*p+q-1)//q-(j*p+q-1)//q for j in range(q)])

assert right(1,2)==F(89,153)
assert left(1,2)==F(9,17)
assert (7+3*right(1,2))/2==F(223,51)
for p in range(0,10):
    for q in range(p+1,11):
        if gcd(p,q)==1:
            assert right(p,q)-left(p,q)==(1-a)**2*a**(q-1)/(1-a**q)

nwords=0
for n in range(1,11):
    for w in product((0,1),repeat=n):
        nwords+=1
        mx=max(tail(w[i:]+w[:i]) for i in range(n))
        if all(w[i] or w[i-1] for i in range(n)) and 2*sum(w)>n:
            assert mx>right(1,2)
        if all(not (w[i] and w[i-1]) for i in range(n)):
            assert mx<=left(1,2)
        assert mx>=left(sum(w),n)
        for p,q in ((0,1),(1,5),(1,3),(1,2),(2,3)):
            if mx<=right(p,q):
                assert sum(w)*q<=p*n
                for i in range(n):
                    m=0
                    for k,b in enumerate(w[i:]+w[:i],1):
                        m+=b
                        assert m*q-p*k<q+9*p
print("Cyclic words checked",nwords)

checked=0
for w in product((0,1),repeat=14):
    if any(x and y for x,y in zip(w,w[1:])):
        continue
    n=len(w)
    z=(-sum((8**j)*pow(9,-j-1,8**n)*b for j,b in enumerate(w)))%8**n or 8**n
    states=[z]
    for b in w:
        assert (9*z+b)%8==0
        z=(9*z+b)//8
        states.append(z)
    lifted=[x+y for x,y in zip(states,states[1:])]
    for i,(x,y) in enumerate(zip(lifted,lifted[1:])):
        assert 8*y-9*x==w[i]+w[i+1]
        assert (8*x-w[i])//17==states[i] and (8*x-w[i])%17==0
        if i+1<len(w):
            assert (states[i]%64 in (0,7,56))
    checked+=1
print("No-11 paths checked", checked)
