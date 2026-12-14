from fractions import Fraction as F
def step(X,b):
    out=set()
    for d,z in X:
        for a in [0,1]:
            h=d+b-a
            e,r=divmod(2*z+3**d*b-a,3**a)
            if not r and 0<=h<=2 and 0<=e<=150*3**h:
                out.add((h,e))
    return out

arcs={}
todo={(0,0)}
while todo:
    x=todo.pop()
    u=step({x},1)
    v=step(step({x},0),1)
    arcs[x]=[u,v]
    todo.update((u|v)-arcs.keys())
bad={(d,z) for d,z in arcs if not d and z%3==1}
core=set(bad)
while True:
    more={x for x,(u,v) in arcs.items() if (u|v)&core}
    if more<=core:break
    core.update(more)
X=[frozenset({(0,0)})]
ids={X[0]:0}
M=[]
for W in X:
    row=[]
    for g in [0,1]:
        if g and W&bad:row.append(-1);continue
        Y=frozenset().union(*(arcs[w][g] for w in W))&core
        if Y not in ids:
            ids[Y]=len(X)
            X.append(Y)
        row.append(ids[Y])
    M.append(row)
print(len(arcs),len(core),len(M))
def bound(a,b):
 v=[1]*len(M)+[0]
 for i in range(90):
    u=v
    v=[a*u[j]+b*u[k] for j,k in M]+[0]
 t=10**9
 L=max((x*t+b*y-1)//(b*y) for x,y in zip(v[:-1],u[:-1]))
 assert all(x*t<=y*b*L for x,y in zip(v[:-1],u[:-1]))
 return F(L,t)
def log(x):
    z=(x-1)/(x+1)
    assert abs(z)<=F(1,2)
    return 2*sum(z**i/i for i in range(1,161,2))
a,b=log(F(2)),log(F(3))
p=2-b/a
slack=F(1,10**9)
for P,X,v,w in [(160,44630,800,100),(162,41721,700,80),(170,51055,0,0)]:
    x=F(X,100000)
    if v:
        V=bound(v,1000)
        W=bound(w,1000)
        cost=log(V)-x*log(F(v,1000))
        lam=(2*a-log(W))/x
        slope=4*a-log(F(8*w,1000))
        print(v,float(V),w,float(W))
    else:
        t=F(63,100)
        Z=sum(t**i for i in range(4))
        assert t*Z>1
        cost=x*log(Z)-(1-x)*log(t)
        lam=2*a/x
        slope=3*a
    rate=a/b*lam*(x-p)/(F(P,100)-1)
    print(P,float(b*100/P-cost),float(lam-slope),float(rate))
    assert cost+slack<b*100/P and lam>slope+slack
    assert rate>F({160:9948,162:724,170:23370}[P],100000)+slack
V=bound(695,1000)
H=log(V)-p*log(F(695,1000))
assert H+slack<F(67738,100000) and b/H>F(16218,10000)+slack
G=-p*log(2*F(331,1000))+p*a-(1-p)*log(F(800534,10**6))
assert 2*(b*10/17-G)/(1-p)>F(19564,10**5)+slack
