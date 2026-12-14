from fractions import Fraction as F

assert 3**10>2**13
bound=F(6,5)
at3=(8*bound+1)/3
at2=(4*at3+1)/3
assert 1+F(2,3)**8*(at2-1)<=bound

def make(lengths):
    gaps=[g for L in lengths for g in (3,2,*([1]*L))]
    endpoint=0
    for j,t in enumerate(reversed(gaps),1):
        m=3**j
        endpoint=(3*endpoint+1)*pow(2,-t,m)%m
    x=endpoint
    for t in gaps:
        x,rem=divmod(2**t*x-1,3)
        assert rem==0 and x>0 and x%2==1
    return x,endpoint

def forward(y):
    return (3*y+1)//2 if y%2 else y//2

def brute(lengths):
    x,X=make(lengths)
    vals={X:0};best=[];costs={X:0};inc=[];most=0
    for depth in range(sum(L+5 for L in lengths)+1):
        hi=max(vals.values())
        best.append({u for u in vals if vals[u]==hi})
        inc.append(hi-most)
        most=hi
        if depth:
            restart=1+min(costs.values())
            costs={u:costs.get(forward(u),restart) for u in best[-1]}
        nxt={2*u:a for u,a in vals.items()}
        nxt.update({(2*u-1)//3:a+1 for u,a in vals.items() if u%3==2})
        vals=nxt
    d=A=0
    for L in lengths:
        w,=best[d]
        assert w%9==5
        odd=(8*w-1)//3
        assert odd in best[d+3] and odd-1 in best[d+3]
        assert forward(odd) not in best[d+2]
        assert forward(odd-1) in best[d+2]
        assert all(forward(u)==w for u in best[d+1])
        assert all(forward(forward(forward(forward(u)))) not in best[d+1] for u in best[d+5])
        expected=[1,0,0,1,0] if d else [1,0,0,0,1]
        assert inc[d+1:d+L+6]==expected+[1]*L
        d+=L+5
        A+=L+2
    assert best[d]=={x}
    odds=0
    for j in range(1,d+1):
        odds+=x%2
        x=forward(x)
        assert 3**odds>2**j
    assert x==X and odds==A
    assert min(costs.values())==2*len(lengths)-1
    print(lengths, d, odds, X, min(costs.values()))
for lengths in [(8,), (9,), (8,8),(9,8),(8,9),(10,9),(8,8,8),(9,8,9)]:
    brute(lengths)
