"""W230. Exact first dates and all affine coefficient checks. Python 3.10+."""
from fractions import Fraction as F


def walk(x,n):
    seq=[x]
    for _ in range(n):
        x=(3*x+1)//2 if x%2 else x//2
        seq.append(x)
    return seq


def odd(path):
    return sum(x%2 for x in path[:-1])


def exclude(Y,D,n,slope):
    trials=0
    assert Y>n+2 and D>Y
    for s in range(n):
        for h in range(s+1):
            m=F(2**s,3**h)
            raw=D*m
            # A route that first becomes affordable after lifting is impossible.
            assert m>=slope or raw<Y+1
            w=raw.numerator//raw.denominator
            for v in range(max(w-s,(2*Y-1)//3+1),min(Y,w)+1):
                trials+=1
                assert walk(v,s)[-1]!=D
    return trials


def example(x,u,j,s,limit,extra):
    a=walk(x,j+1)
    b=walk(u,s)
    H,Z=a[-2:]
    V=min(a[1:j+1])
    Y=V-1
    k=a.index(V)
    assert H%2 and Z==b[-1] and s<j+1
    assert max(x,u)<=Y<H<limit*Y
    assert max(a)<6*Y and max(b)==72*Y+extra
    # H and Z change by dh and dz per unit parameter.
    dh=2*3**(j+1)
    dz=3*dh//2
    dx=dh*2**j//3**odd(a[:-1])
    du=dz*2**s//3**odd(b)
    assert dx%2**(j+1)==du%2**s==0
    da=[r-v for r,v in zip(walk(x+dx,j+1),a)]
    db=[r-v for r,v in zip(walk(u+du,s),b)]
    dv=da[k]
    assert da[-2:]==[dh,dz] and db[-1]==dz
    assert max(dx,du)<dv==min(da[1:j+1])
    assert dv<dh<limit*dv and max(da)<6*dv
    assert max(db)==db[b.index(max(b))]==72*dv
    checks=[exclude(Y,H,j,F(dv,dh)),exclude(Y,Z,s,F(dv,dz))]
    print('ratio',limit,'extra',extra,'dates',j,s,'minimum date',k)
    print('Y,H,Z',Y,H,Z)
    print('peak',max(b),'at',b.index(max(b)),'trials',checks)
    print('original', ''.join(str(i%2) for i in a[:-1]))
    print('rival   ', ''.join(str(i%2) for i in b[:-1]))


if __name__=='__main__':
    example(223162778500342097070304221330327463,
            238309080361449299947634439477258879,117,107,F(9,8),188)
    example(45888236199,51624265727,36,34,F(51,50),242)
