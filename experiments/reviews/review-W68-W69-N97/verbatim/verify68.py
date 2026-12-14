from itertools import combinations
import json
from fractions import Fraction

# Verify that every set of retained equations one order lower has
# independent columns modulo a prime, sufficient for independence over Q.
def full(rows,width,p=1000000007):
    basis={}
    for v in rows:
        for j in range(width):
            x=v[j]
            if x==0:continue
            if j not in basis:
                a=pow(x,-1,p)
                basis[j]=[(y*a)%p for y in v]
                break
            v=[(y-x*z)%p for y,z in zip(v,basis[j])]
        if len(basis)==width:return True
    return False

def last_independent(rows):
    # Eliminate from the left over the rationals. A pivot in the final
    # column excludes all forward recurrences at this width.
    a=[list(map(Fraction,row)) for row in rows]
    for j in range(len(a[0])):
        h=next((i for i,row in enumerate(a) if row[j]),None)
        if h is None:
            if j==len(a[0])-1:return False
            continue
        v=a.pop(h)
        if j==len(v)-1:return True
        for i,row in enumerate(a):
            if row[j]:
                t=row[j]/v[j]
                a[i]=[x-t*y for x,y in zip(row,v)]
    return False

n,u,j,e,ans=json.loads(next(s for s in open('bench68.jsonl') if json.loads(s)[0]==57))
for k,(width,C,D) in enumerate(ans):
    m=n-width+1
    masks_tested=0
    dependent=0
    for holes in combinations(range(m),4 if k else 0):
        if sum(i-1 not in holes for i in holes)>k:continue
        masks_tested+=1
        if not full([e[i:i+width] for i in range(m) if i not in holes],width):
            dependent+=1
            assert last_independent([e[i:i+width] for i in range(m) if i not in holes])
    print(k,width,masks_tested,dependent)
