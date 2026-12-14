from fractions import Fraction as F
from itertools import product

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def path(x,n):
    xs=[x]
    for i in range(n):
        xs.append(step(xs[-1]))
    return xs

def construct(blocks,K):
    gaps=[]
    marks=[]
    for L,p in blocks:
        n=sum(gaps)
        gaps.extend([1]*L+[2]+[1]*p+[3])
        marks.extend(range(n+L+3,n+L+p+3))
    a,b=0,0
    bits=[u for g in gaps for u in [1]+[0]*(g-1)]
    for i,u in enumerate(bits):
        if u:
            b=3*b+2**i
            a+=1
    n=len(bits)
    j=0
    while 3**j<2**K:j+=1
    M=2**(n+1)
    w=3**j*((2**n-b)*pow(3**(a+j),-1,M)%M)
    xs=path(w,n)
    assert [x%2 for x in xs]==bits+[1]
    odds=0
    for i,x in enumerate(xs[:-1],1):
        odds+=x%2
        assert 3**odds>2**i
    for i in marks:
        assert xs[i]%3==2
        v=(xs[i]-2)//3
        for r in range(1,min(n-i,52)+1):
            v=step(v)
            if v==xs[i+r]:break
        assert v==xs[i+r]
        ys=path((xs[i]-2)//3,r)
        assert sum(x%2 for x in ys[:-1])==1+sum(x%2 for x in xs[i:i+r])
    return xs,marks

def inverse_test(blocks,K):
    xs,marks=construct(blocks,K)
    n=len(xs)-1
    A=sum(x%2 for x in xs[:-1])
    tree={xs[-1]:0}
    for d in range(1,n+K+1):
        nxt={2*y:m for y,m in tree.items()}
        nxt.update({(2*y-1)//3:m+1 for y,m in tree.items() if y%3==2})
        tree=nxt
        a=max(tree.values())
        assert 3**a*2**n<=3**A*2**d
        if d==n:
            assert [y for y,m in tree.items() if m==A]==[xs[0]]

def unlimited_test(seed,n,expected):
    xs=path(seed,n)
    X=xs[-1]
    A=sum(x%2 for x in xs[:-1])
    assert 2<X and X*2**n<(seed+2)*3**A
    assert X not in xs[:-1]
    # Induct on the seed. The orbits of 1 and 2 stay in {1,2}.
    for y in range(3,seed):
        z=y
        for _ in range(2000):
            assert z!=X
            z=step(z)
            if z<y:break
        else:raise AssertionError(y)
    for y in (seed,seed+1):
        z=y
        for i in range(2000):
            assert z!=X or (y==seed and i==n)
            z=step(z)
            if z==1:break
        else:raise AssertionError(y)
    assert all(3**sum(x%2 for x in xs[:j])>2**j for j in range(1,n+1))
    # Check every suffix maximum by a fresh full inverse tree.
    tree={X:0}
    losses=[]
    for j in range(n-1,-1,-1):
        tree={**{2*y:m for y,m in tree.items()},
              **{(2*y-1)//3:m+1 for y,m in tree.items() if y%3==2}}
        if xs[j]%2 and tree[xs[j]]<max(tree.values()):
            losses.append(j)
    assert sorted(losses)==expected
    print(seed,X,n,sorted(losses))

assert 1+F(130,27)*F(2,3)**4<2
assert F(3,2)**4*F(3,4)>2 and F(3,2)**5*F(3,4)>4
for a,b in product([1,2,3],repeat=2):
    for K in (0,4,8):
        inverse_test([(4,a),(4,b)],K)
for K in [0,100,1000]:
    xs,marks=construct([(4,50)]*10,K)
    assert len(marks)==500 and len(xs)==591
unlimited_test(325791,21,list(range(7,19)))
unlimited_test(462751,22,[7,17,18,19])
