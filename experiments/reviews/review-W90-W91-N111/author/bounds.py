"""All comparisons use integer or rational arithmetic. Keep assertions enabled."""
from dataclasses import dataclass
from horizon import F,B,P,Q,R,S,L,l,M,m,theta

N,A=P+R,Q+S
U=2**81
z=B*(N*L-A*m)
g=B*(S*M-R*l)
assert 0<z and 11033906236<g
assert 4*z>8599451764
assert U<1024*B and 10*l<7
assert N*S-A*R==1 and 2*R<N
assert 2*g+z-theta*(Q-S)/3>23*10**9
assert g+z-theta*Q/3-220*F(1,3)>2062800
assert B*(N*l-A*M)<theta*A/3

@dataclass
class Result:
    depth:int
    forward:int
    backward:int
    right:int
    left:int
    charge:int
    count:int
    narrow:int
    separated:int
    delay:int
    spacing:int

def period(p,q,sign):
    # sum over one period, divided by one minus its geometric ratio
    if sign==1:
        top=sum(3**(p*j//q) << (q-j) for j in range(1,q+1))
        return F(top,2**q-3**p)
    top=sum(3**(p-(p*j+q-1)//q) << j for j in range(1,q+1))
    return F(top,3**p-2**q)

def estimate(depth):
    assert 1<=depth<=24726
    # Consecutive reduced fractions bracketing log(2)/log(3).
    p,q,r,s=0,1,1,1
    while q+s<=depth:
        if (q+s)*L>(p+r)*m:
            p,q=p+r,q+s
        else:
            assert (q+s)*l<(p+r)*M
            r,s=p+r,q+s
    assert r*q-p*s==1 and q+s>depth
    plus=q*L-p*m
    minus=r*M-s*l
    eps=F(depth,3*B)
    assert min(plus,minus)-eps>F(1,100000)
    assert 1/(1-700000*eps)<1+F(1,10**10)
    # Ceilings on displacement per unit natural log lost.
    right=int(q/(plus-eps))+1
    left=int(s/(minus-eps))+1
    charge=int((1+F(1,10**10))*(1+period(p,q,1)+period(r,s,-1)))+1
    def required(limit):
        high=(N//81+1)*50*F(B,limit)
        return int((4*z-high-left-right)//charge)+1
    count=required(U)
    narrow=required(16*B)
    delay=7*left+depth
    spacing=int(2062800-theta*delay/3)
    return Result(depth,q,s,right,left,charge,count,narrow,(count+1)//2,delay,max(0,spacing))

def check_high():
    phases=[F(1)]
    for _ in range(80):
        v=phases[-1]/2
        phases.append(v if v>=1 else 3*v)
    for p in phases:
        total=sum(p/t if t>=p else p/(3*t) for t in phases)
        assert total<50*(1-F(81,3*B))

if __name__=='__main__':
    check_high()
    for depth in [83,484,1053,24726]:
        row=estimate(depth)
        assert g-theta*row.delay/3-F(220,3)>11*10**9
        print(row)
