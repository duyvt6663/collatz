MULTI=0
from collections import defaultdict
def step(x):
    return (3*x+1)//2 if x%2 else x//2

def collision_check(w,n=18,L=3,R=4):
    x=[w]
    for _ in range(n):
        x.append(step(x[-1]))
    if len(set(x))!=n+1:
        return 0,0
    images=defaultdict(lambda:defaultdict(set))
    cases=0
    for e in range(1,n-R+1):
        if x[e]%3!=2:continue
        v=2*x[e] if x[e-1]%2 else (2*x[e]-1)//3
        tree={v:v%2}
        odd={}
        m=0
        for i in range(e-1,-1,-1):
            if x[i]%2:
                m+=1
                odd[m]=i
        for d in range(1,e+5):
            if d>L:
                for y,a in tree.items():
                    if a not in odd or d>e-odd[a]+4:continue
                    z=y
                    for _ in range(L):z=step(z)
                    images[z][e-d].add((e,odd[a]))
                    cases+=1
            tree={**{2*z:a for z,a in tree.items()},
                  **{(2*z-1)//3:a+1 for z,a in tree.items() if z%3==2}}
    collisions=0
    global MULTI
    MULTI+=sum(len(g)>1 for g in images.values())
    for group in images.values():
        keys=sorted(group)
        assert all(b-a>R for a,b in zip(keys,keys[1:]))
        for pairs in group.values():
            assert len({e for e,i in pairs})==1 and len(pairs)<=L+1
            collisions+=len(pairs)>1
    return cases,collisions


print(tuple(map(sum,zip(*(collision_check(w) for w in range(1,513))))), 'image groups with >1 aligned date:', MULTI)
