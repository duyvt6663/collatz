"""Construct examples at arbitrary size by lifting the parity word one bit at a time."""
from proof import F, X0, U0, H0, Z0, P, Q, trace, word
def pre(y,Y,limit):
  def go(z,s,h):
    if z<=Y:
      yield s,z,h
      return
    n=limit-s
    if n<1 or (z+1)*2**n>(Y+1)*3**n:return
    if z%3==2:yield from go((2*z-1)//3,s+1,h+1)
    if z%3:yield from go(2*z,s+1,h)
  return sorted(go(y,0,0))



def residue(w):
    x=0
    for i,k in enumerate(w):
        if trace(x,i)[-1]%2!=int(k):
            x+=1<<i
    assert word(trace(x,len(w)))==w
    return x


def instance(p0,Y):
    m=0
    R=F(3,4)**p0
    while R<F(33,25):
        R*=F(3,2)
        m+=1
    p=p0
    if R>F(44,25):
        R*=F(3,4)
        p+=1
    assert F(33,25)<=R<=F(44,25)
    w='1'*m+'10'*p+P
    L=len(w)
    x0=residue(w)
    Xstart=trace(x0,m+2*p)[-1]
    increment=3**(m+p)*2**37
    lo=-((4*Xstart-5*Y)//(4*increment))
    hi=(127*Y-100*Xstart)//(100*increment)
    assert hi>=lo>=0
    x=x0+(lo<<L)
    seq=trace(x,L)
    X=seq[m+2*p]
    assert 5*Y<=4*X and 100*X<=127*Y
    assert X%3**p==1 and (X-X0)%2**37==0
    H,Z=seq[-2:]
    u=(3*X+11)//4
    assert 0<u<=Y and x<=Y<min(seq[1:])
    assert word(seq)==w and '00' not in w and H%2==1
    assert trace(u,35)[-1]==Z
    LB=37+(3**p).bit_length()
    return (Y,p,m,hi-lo+1,x,X,u,H,Z,LB,L-1)


if __name__=='__main__':
    print('Y p m count x X u H Z lowerH upperH')
    for p0 in (2,5,8,12,20,50):
        out=instance(p0,1<<(56+3*p0))
        Y,p,m,count,x,X,u,H,Z,lower,upper=out
        print(*out)
        if p0<=5:
            assert pre(Z,Y,35)==[(35,u,23)]
            print('first H',next(n for n in range(lower,upper+1) if pre(H,Y,n)))
            assert not pre(H,Y,lower-1)
