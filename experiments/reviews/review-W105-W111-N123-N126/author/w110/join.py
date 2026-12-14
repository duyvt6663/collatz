"""Minimum positive seed for k consecutive G blocks, including odd endpoint."""
from bisect import bisect_left
from itertools import product

X='1112222'
Y='11112222222'
G=[X*i+Y+X*(6-i) for i in range(7)]
P=3**53
Q=2**84
assert all(len(g)==53 and sum(map(int,g))==84 for g in G)
assert P>Q

def constant(g):
    c=t=0
    for d in g:
        c=3*c+(1<<t)
        t+=int(d)
    return c

C=[constant(g) for g in G]

def contributions(k):
    modulus=2*Q**k
    inv=pow(P,-1,modulus)
    return [[-c*Q**j*pow(inv,j+1,modulus)%modulus for c in C]
            for j in range(k)]

def halves(rows,modulus):
    vals=[(0,0)]
    for row in rows:
        vals=[((a+c)%modulus,7*w+d) for a,w in vals for d,c in enumerate(row)]
    return vals

def word(w,k):
    return ''.join(str(w//7**i%7) for i in reversed(range(k)))

def minimum(k):
    rows=contributions(k)
    m=2*Q**k
    h=k//2
    left=halves(rows[:h],m)
    right=sorted(halves(rows[h:],m))
    ans=(m+1,0,0)
    for a,u in left:
        i=bisect_left(right, ((-a-Q**k)%m,-1))
        b,v=right[i%len(right)]
        ans=min(ans,((a+b+Q**k)%m or m,u,v))
    x,u,v=ans
    return x,word(u,h)+word(v,k-h)

def verify(x,w):
    for d in w:
        for g in G[int(d)]:
            assert x%2==1
            x,rem=divmod(3*x+1,1<<int(g))
            assert rem==0 and x%2==1
    return x

def brute(k):
    # Direct odd endpoint inversion, with no split and no precomputed C.
    m=2*Q**k
    third=pow(3,-1,m)
    best=m+1
    for w in product(G,repeat=k):
        y=1
        for g in ''.join(w)[::-1]:
            y=((y<<int(g))-1)*third%m
        best=min(best,y)
    return best

if __name__=="__main__":
    for k in [1,2,3,4,5,6,8,10,12]:
        x,w=minimum(k)
        verify(x,w)
        if k<=4:
            assert brute(k)==x
        print(k,x.bit_length()-1,w)
        if k==12:
            print(x)
