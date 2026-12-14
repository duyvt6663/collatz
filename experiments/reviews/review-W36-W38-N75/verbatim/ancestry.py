"""Finite-depth search for first-band sources."""
from functools import cache


@cache
def limit(B,d):
    return B*3**d>>d


def under(B,d,v):
    return v+1<=limit(B,d)


def inputs(k,u,n):
    B=1<<k
    assert u>B and n>0
    stack=[(u,0)]
    out=[]
    work=0
    while stack:
        v,d=stack.pop()
        if v<=B:
            if v<B and v>B//2:out.append((v,d))
            continue
        if d>=n or v%3==0 or not under(B,n-d,v):continue
        work+=1
        stack.append((2*v,d+1))
        if v%3==2:stack.append(((2*v-1)//3,d+1))
    return out,work


if __name__=='__main__':
    for u in (2551808587758695,3827712881638043,4306176991842799,6459265487764199):
        for n in (73,90,120):
            print(u,n,*inputs(29,u,n),flush=True)
