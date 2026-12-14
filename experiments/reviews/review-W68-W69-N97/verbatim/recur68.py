from functools import lru_cache
from math import gcd
from random import Random
import json

def control(n,a,rng):
    e=[0]*n
    for j,i in enumerate(sorted(rng.sample(range(n-a+1),a))):
        e[i+j]=1
    return tuple(e)

@lru_cache(None)
def masks(m,s,k):
    if s>=m or not s:return (tuple(range(min(s,m))),)
    out=[tuple(range(i,i+s)) for i in range(m-s+1)]
    if k==2:
        for a in range(1,s):
            for i in range(m-s):
                for j in range(i+a+1,m-s+a+1):
                    out.append(tuple(range(i,i+a))+tuple(range(j,j+s-a)))
    return tuple(out)

def eliminate(rows):
    piv={}
    for v in rows:
        for j,x in enumerate(v):
            if not x:continue
            if j not in piv:
                g=gcd(*v)
                piv[j]=[a//g for a in v] if g>1 else v
                break
            w=piv[j]
            y=w[j]
            g=gcd(x,y)
            a,b=y//g,x//g
            v[:]=[a*u-b*t for u,t in zip(v,w)]
    return piv

def vector(piv,h,target):
    c=[0]*h
    c[target]=1
    for j in sorted(piv,reverse=True):
        row=piv[j]
        t=-sum(a*b for a,b in zip(row[j+1:],c[j+1:]))
        if t:
            g=gcd(t,row[j])
            c=[a*(row[j]//g) for a in c]
            c[j]=t//g
    g=gcd(*c)*(1 if c[target]>0 else -1)
    return tuple(a//g for a in c)

def check(e,r,s,k):
    m=len(e)-r
    # Left nullspace of the history columns. It tests all erasure sets.
    piv=eliminate([list(e[j:j+m]) for j in range(r)])
    H=[vector(piv,m,i) for i in range(m) if i not in piv]
    y=[sum(a*b for a,b in zip(row,e[r:])) for row in H]
    active=any(y)
    for D in masks(m,s,k):
        if active and len(H)>len(D):
            # The projected target must be in the span of erased coordinates.
            z=eliminate(([row[i] for i in D]+[t] for row,t in zip(H,y)))
            if len(D) in z:continue
        P=eliminate(list(e[i:i+r+1]) for i in range(m) if i not in D)
        if r not in P:
            C=vector(P,r+1,r)
            assert all(i in D or sum(a*b for a,b in zip(e[i:],C))==0 for i in range(m))
            return r,C,D

def solve(e,s,k,start=None):
    n=len(e)
    r=max(0,(n-s+1)//2) if start is None else start
    found=check(e,r,s,k)
    if found:
        while r:
            result=check(e,r-1,s,k)
            if not result:break
            found=result
            r-=1
        return found
    while not found:
        r+=1
        found=check(e,r,s,k)
    return found

def run(e):
    base=solve(e,0,0)
    one=solve(e,4,1)
    two=solve(e,4,2,one[0]-1 if one[0] else 0)
    return [base,one,two]

if __name__=='__main__':
    import sys
    rng=Random(68)
    for line in open('minima68.txt'):
        N,u,word=line.split()
        e=tuple(int(x=='A') for x in word)
        n=len(e)
        for j in range(int(sys.argv[1])+1):
            w=control(n,sum(e),rng) if j else e
            print(json.dumps([n,u,j,w,run(w)]),flush=True)
