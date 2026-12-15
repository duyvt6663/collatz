"""Referee: check W229's paired-group algebra on REAL loss pairs found by brute force (sign sg).
For every loss (odd H in (Y,9Y/8], first date j, a route of length r<=j to Z=T(H)) take each shortest-type
route trimmed at its last visit <=Y, and the first-arrival original path. Pair reverse groups by ordinal and check:
u = 2^d v + E with E integer >=0, E even iff d==0, while d>=0; first crossing has d=0, k=2, l=1 and 3 | 4E-1 (+1 map).
Usage: python3 pairs.py Ylo Yhi N sg"""
import sys
from collections import defaultdict
Ylo,Yhi,N,sg=map(int,sys.argv[1:5])
def T(x): return (3*x+sg)//2 if x&1 else x//2
traj=[None]; occ=defaultdict(list)
for x in range(1,Yhi+1):
    t=[x]
    for _ in range(N): t.append(T(t[-1]))
    traj.append(t)
    for i,v in enumerate(t): occ[v].append((x,i))
def groups(path):
    gl=[]; i=len(path)-1; cnt=0; ends=[]
    while i>0:
        cnt+=1; i-=1
        if path[i]%2==1: gl.append(cnt); ends.append(path[i]); cnt=0
    return gl,ends,cnt
st=defaultdict(int); bad=[]
for Y in range(Ylo,Yhi+1):
    for H in range(Y+1,(9*Y)//8+1,1):
        if H%2==0: continue
        lst=[(x,i) for x,i in occ.get(H,()) if x<=Y]
        if not lst: continue
        j=min(i for x,i in lst)
        Z=T(H)
        routes=[(x,i) for x,i in occ.get(Z,()) if x<=Y and i<=j]
        if not routes: continue
        x0=min(x for x,i in lst if i==j)
        orig=traj[x0][:j+2]
        for x,r in routes:
            b=traj[x][:r+1]
            last=max(i for i in range(r+1) if b[i]<=Y); b=b[last:]
            go,eo,_=groups(orig); gr,er,rem=groups(b)
            st['pairs']+=1
            if rem: bad.append(('rival start even?',Y,H,x)); continue
            S=Sp=0; d=0; E=0; v=Z; u=Z
            for h,(k,l) in enumerate(zip(go,gr)):
                e=d+l-k
                v2,u2=eo[h],er[h]
                if e<0:
                    st['crossings']+=1
                    if sg==1 and not (d==0 and k==2 and l==1 and (4*E-1)%3==0): st['crossing not of form d=0,k=2,l=1 (expected when orig group>2 allowed)']+=1
                    if sg==1 and d==0 and k==2 and l==1: st['crossing d0k2l1']+=1
                    break
                E2=u2-2**e*v2
                if sg==1 and E2!=(2**l*E+2**e-1)//3: bad.append(('recurrence',Y,H,x,h))
                if E2<0: st['negative E']+=1
                if (E2%2==0)!=(e==0): bad.append(('parity',Y,H,x,h))
                d,E=e,E2
            else:
                st['no crossing before one path ran out']+=1
print('sign',sg,dict(st)); print('bad',len(bad),bad[:10])
