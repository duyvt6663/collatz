from itertools import product
from random import Random

U=1757005233341168997617774376331015505287

def bits(u,n):
    v=u+1
    out=[]
    for _ in range(n):
        b=v%8
        if b>1 or (b==1 and out and out[-1]):raise ValueError('forbidden digit')
        out.append(b)
        v=9*v//8
    return out

def residue(e):
    v=0
    M=8**len(e)
    inv=pow(9,-1,M)
    for b in reversed(e):v=((8*v+b)*inv)%M
    return v

def first(e,d):
    M=8**d
    r=residue(e[:d])
    for j in range(len(e)-d):
        s=residue(e[j+1:j+1+d])
        c,rem=divmod(8*s-9*r+e[j],M)
        assert not rem
        if c:return j,c
        r=s
    return None

def lower(d,j):
    return 8**(d+j+1)//9**(j+1)

def filter_check():
    c=[-1,0,-1,-3,2,-1,-1,3,-1,1]
    d=9
    assert sum(z*9**j*8**(d-j) for j,z in enumerate(c))==1
    R=[sum(c[j]*9**(j-1-i)*8**(d-j+i) for j in range(i+1,d+1)) for i in range(d)]
    def values(a):
        for e in product([0,1],repeat=len(a)):
            if any(x*y for x,y in zip(e,e[1:])):continue
            yield sum(x*y for x,y in zip(a,e))
    assert min(values(c))==-6 and max(values(c))==6
    return min(values(R)),max(values(R))

if __name__=='__main__':
    e=bits(U,57)
    for d in range(40,46):print(d,first(e,d))
    x=U+1
    for j in range(11):
        if j in (9,10):print(j,x,x/8**44)
        x=9*x//8
    print('lower',lower(44,9),lower(44,9)/U)
    print('range',filter_check())
    rng=Random(59)
    e=[a for _ in range(300) for a in (1,0,rng.randrange(2),0)]
    indices=[first(e,d)[0] for d in range(16,513)]
    print('control',len(indices),max(indices))
