from collections import Counter
from fractions import Fraction as F

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def winner_values(X,n):
    tree={X:0}
    best=[0]
    for _ in range(n):
        nxt={2*y:c for y,c in tree.items()}
        nxt.update({(2*y-1)//3:c+1 for y,c in tree.items() if y%3==2})
        tree=nxt
        best.append(max(tree.values()))
    return best[::-1],tree

def classify(x,d,t):
    if x[t]%2 and d[t] in (1,2):return 'odd'
    if x[t]%2==0 and d[t]==2:return 'double'
    if x[t]%2==0 and x[t]%3==2 and d[t]==1 and d[t+1]==0:
        return 'delayed'

n=18
stats=Counter()
branches=Counter()
examples={}
for X in range(1,513):
    best,tree=winner_values(X,n)
    for seed,value in tree.items():
        x=[seed]
        for i in range(n):x.append(step(x[-1]))
        assert x[-1]==X
        d=[best[0]-value]
        for i in range(n):
            d.append(d[-1]+x[i]%2-best[i]+best[i+1])
        assert d[-1]==0
        last=None
        for s in range(n):
            if x[s]%2:
                last=s
                continue
            if last is None or x[s]%3!=1 or d[s]!=1 or d[s+1]!=0:continue
            j=s-last
            assert j%2==0
            l=s+1
            while l<n and x[l]%2==0:l+=1
            if l==n or s<4:continue
            assert l<=s+2
            z=(x[s]-1)//3
            if z%3==2:
                key='two'
                r=s-1
            elif z%3==1:
                key='one'
                r=s-2
            elif j>=4:
                key='earlier'
                r=s-4
            elif l==s+2:
                key='four'
                r=s-3
            else:
                a=l
                while a<n and x[a]%2:a+=1
                if a+2>n:
                    stats['short-end']+=1
                    continue
                assert x[a]%4==2
                key='three'
                r=s-3
            branches[key]+=1
            if key in ('two','one','earlier') and x[r]%2==0:
                assert d[r]>=2
            else:
                assert d[r]>=1
            valid=[]
            for t in range(s-4,s):
                c=classify(x,d,t)
                if c and sum(v%2 for v in x[t:s])<=1 and x[t]<=16*x[s]:
                    valid.append(c)
            assert valid,(seed,X,s,x,d)
            stats[tuple(sorted(set(valid)))]+=1
            examples.setdefault(key,(seed,X,s,x[s]))
print(branches,stats,examples)
assert len(branches)==5
G=F(47404,1000)
budget=291333700-5*G
assert budget>6000000*(G+1) and budget>3070000*2*G

assert sum(branches.values())==57238
def phase(i):
    q=F(3)**i
    while q<1:q*=2
    while q>=2:q/=2
    return 1/q
B=2075<<60
A=137528045312
phase_cap=max(sum(phase(j-i) for j in range(65)) for i in range(65))/(1-F(65,3*B))
first_mass=(1-F(2**102,3**65))*6449588823-65-F(A-65,128)-F(1347472347410049,2**20)
assert first_mass>19309736*phase_cap and phase_cap<G
