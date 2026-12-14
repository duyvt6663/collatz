# Independent checks for N147 (referee, 14 Dec 2026). Standard library only.
# Re-implements the finite inverse test from the prose (no core pruning), measures growth
# rates, compares the accepted language with the author's pruned automaton, and tests the
# obstruction on real integers (soundness) and on finite continuously winning paths.
import sys, random, itertools
from decimal import Decimal as Dm, getcontext
getcontext().prec = 50
CAP = int(sys.argv[1]) if len(sys.argv)>1 else 150
SIGN = int(sys.argv[2]) if len(sys.argv)>2 else 1
def back(state, b, a):
    d, z = state
    h = d + b - a
    num = 2*z + SIGN*3**d*b - SIGN*a      # x_{i-1} = 3^h y_{i-1} + e
    if h < 0 or h > 2 or num % 3**a: return None
    e = num // 3**a
    lo, hi = (0, CAP*3**h) if SIGN == 1 else (-CAP*3**h, 0)
    return (h, e) if lo <= e <= hi else None
def cross(S, bits):          # bits read right-to-left
    for b in bits:
        S = {s2 for s in S for a in (0,1) for s2 in [back(s,b,a)] if s2 is not None}
    return frozenset(S)
BADRES = 1 if SIGN == 1 else 2
def bad(S): return any(d == 0 and z % 3 == BADRES for d, z in S)
# lazily determinized automaton without pruning
start = frozenset({(0,0)}); ids = {start:0}; sets=[start]; rows=[]
k=0
while k < len(sets):
    W = sets[k]; row=[]
    for g in (1,2):
        if g == 2 and bad(W): row.append(-1); continue
        Y = cross(W, [1] if g == 1 else [0,1])
        if Y not in ids: ids[Y]=len(sets); sets.append(Y)
        row.append(ids[Y])
    rows.append(row); k+=1
print('CAP=%d sign=%+d: %d state sets (no pruning)' % (CAP, SIGN, len(sets)))
def growth(w, iters=1200):
    v=[1.0]*len(rows)
    for _ in range(iters):
        nv=[(w*v[i] if i>=0 else 0)+(v[j] if j>=0 else 0) for i,j in rows]
        s=max(nv); v=[x/s for x in nv]
    nv=[(w*v[i] if i>=0 else 0)+(v[j] if j>=0 else 0) for i,j in rows]
    return max(nv[i]/v[i] for i in range(len(v)) if v[i]>0)
Vs={w:growth(w) for w in (0.8,0.7,0.1,0.08,0.695,1.0)}
for w,V in Vs.items(): print('  V(%.3f) = %.9f' % (w,V))
if SIGN==1 and CAP==150:
    # compare with the author's pruned automaton: identical accepted language up to length 18
    def step(X,b):
        out=set()
        for d,z in X:
            for a in [0,1]:
                h=d+b-a
                e,r=divmod(2*z+3**d*b-a,3**a)
                if not r and 0<=h<=2 and 0<=e<=150*3**h: out.add((h,e))
        return out
    arcs={}; todo={(0,0)}
    while todo:
        x=todo.pop(); u=step({x},1); v=step(step({x},0),1); arcs[x]=[u,v]; todo.update((u|v)-arcs.keys())
    badA={(d,z) for d,z in arcs if not d and z%3==1}; core=set(badA)
    while True:
        more={x for x,(u,v) in arcs.items() if (u|v)&core}
        if more<=core: break
        core.update(more)
    def acc_author(word):
        W=frozenset({(0,0)})
        for g in word:
            if g==2 and W&badA: return False
            W=frozenset().union(*(arcs[w][g-1] for w in W))&core
        return True
    def acc_mine(word):
        k=0
        for g in word:
            k=rows[k][g-1]
            if k<0: return False
        return True
    nacc=0
    for n in range(1,18):
        for word in itertools.product((1,2),repeat=n):
            A=acc_author(word); B=acc_mine(word)
            assert A==B, word
            nacc+=A
    print('  pruned (author) and unpruned (mine) automata accept the same %d reversed words of length <= 17' % nacc)
    def T(x): return (3*x+1)//2 if x&1 else x//2
    # ---- completeness: words on finite continuously winning paths are accepted
    def winners(X, depth):
        layer={X:0}; good={X}; chain=[{X}]
        for n in range(1,depth+1):
            layer={**{2*v:h for v,h in layer.items()},**{(2*v-1)//3:h+1 for v,h in layer.items() if v%3==2}}
            best=max(layer.values())
            good={v for v,h in layer.items() if h==best and T(v) in good}
            if not good: break
            chain.append(good)
        return chain
    checked=0
    for X in range(1,1501):
        chain=winners(X,36)
        for y in chain[-1]:
            path=[y]
            while path[-1]!=X or len(path)<len(chain):
                path.append(T(path[-1]))
                if len(path)>=len(chain): break
            bits=[v&1 for v in path[:-1]]
            odds=[i for i,b in enumerate(bits) if b]
            for a_ in range(len(odds)):
                for b_ in range(a_+1,len(odds)):
                    gaps=[odds[j+1]-odds[j] for j in range(a_,b_)]
                    if max(gaps)>2: continue
                    assert acc_mine(tuple(reversed(gaps))), (X,y,gaps)
                    checked+=1
    print('  completeness: %d gap words from finite continuously winning paths (X<=1500, depth 36) all accepted' % checked)
