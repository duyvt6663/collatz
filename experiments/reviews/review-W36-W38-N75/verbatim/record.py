from screen import gain
from heapq import heappush, heappop


def search(k,u,z,budget=2000000,all_paths=False,a=3,sign=1):
    B=1<<k
    if not (B<u<=z<u+gain(k,u,a,sign) and (a,sign) in [(3,1),(3,-1),(5,1)]):
        raise ValueError("unsupported rule or threshold")
    stack=[(u,0,0)]
    nodes=0
    roots=[]
    maxd=0
    while stack:
        v,d,s=heappop(stack)
        maxd=max(maxd,d)
        if v<=B:
            if B//2<v<B:
                roots.append((v,d))
                if not all_paths:break
            continue
        if v%a==0:continue
        nodes+=1
        if nodes>budget:raise RuntimeError("unfinished tree")
        for w in ((2*v,(2*v-sign)//a) if (2*v-sign)%a==0 else (2*v,)):
            c=s+1 if w>z else 0
            if c>=k:continue
            if c and ((w+1)<<(k-c))>(z+1)*a**(k-c):continue
            heappush(stack,(w,d+1,c))
    return sorted(roots),nodes,maxd


def charge(k,u):
    upper=u+gain(k,u)
    lo,hi=u,upper
    while lo<hi:
        z=(lo+hi)//2
        if search(k,u,z)[0]:hi=z
        else:lo=z+1
    return upper-lo


if __name__=='__main__':
    for u in (2551808587758695,3827712881638043,4306176991842799,6459265487764199):
        for z in (u,u+gain(29,u)-1):
            print(u,z,search(29,u,z),flush=True)
