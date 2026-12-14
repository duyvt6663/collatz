from horizon import F,B,P,Q,R,S,L,l,M,m,theta
N,A=P+R,Q+S
K=1053
U=2**81
E=F(N,3*B)
Z=B*(N*L-A*m)
assert E<F(1,10**10) and 1/(1-E)<1+F(1,10**9)
assert P*S-Q*R==1 and 0<Z
assert U<1024*B and 10*l<7
def verify(K,p,q,a,b):
    assert a*q-p*b==1 and q+b==K+1
    d1=q*L-p*m
    d2=a*M-b*l
    assert min(d1,d2)>E
    right=int(q/(d1-E))+1
    left=int(b/(d2-E))+1
    for h in range(1,K+1):
        e=h*L//m
        assert h*L-e*m-E>=F(h,right)
        assert (e+1)*M-h*l-E>=F(h,left)
    up=sum(F(3**(j*p//q),2**j) for j in range(1,q+1))/(1-F(3**p,2**q))
    down=sum(F(2**j,3**((j*a+b-1)//b)) for j in range(1,b+1))/(1-F(2**b,3**a))
    C=int((1+up+down)/(1-E))+1
    phases=[F(1)]
    for _ in range(80):
        v=phases[-1]/2
        phases.append(v if v>=1 else 3*v)
    for f in phases:
        assert sum(f/t if t>=f else f/(3*t) for t in phases)<50*(1-F(81,3*B))
    def count(V):
        return int((4*Z-(N//81+1)*50*F(B,V)-2*K-left-right)//C)+1
    cap=1+(N-2*K)//(K+1)
    print('R L C',right,left,C,'lower bounds',count(U),count(16*B),'cap',cap)
    return count(U),count(16*B),cap
wide,narrow,cap=verify(1053,306,485,359,569)
assert wide>=13822 and narrow>=309
assert verify(484,253,401,53,84)==(82266,1844,449436688)
# Test the real, branch-labelled construction.
D=min(min(h*A%N,(-h*A)%N) for h in range(1,K+1))
assert D==202823518
assert (D-2*K)*100>98*cap
assert M/N>N*l-A*M>0 and F(A,42*B+1)>N*l-A*M
assert 3**11*1 <  (F(46,10))**8 # 3^(1+3/8)
assert F(N-A,N)<F(3,8)
assert F(3*46,10)/(1-F(N,9*B))<14
assert 14*theta>1 and F(1,3)<theta
assert 3**(130-3)>4**100*(1+F(1,10**9))**100
r=sorted((-j*A)%N for j in range(81))
assert 100*max(v-u for u,v in zip(r,r[1:]+[N]))<3*N
assert 2*(N-A)<N and 36*N<100*(N-A)
slots=[]
for j in range(1,81):
    t=(-j*A)%N
    assert t+D<=N
    if t<N-A:
        assert t+D<=N-A
        slots.append(j)
assert len(slots)==29 and 47 in slots and D<2**28
assert 100*((-47*A)%N)>30*N
assert N//81-2*D>163471926
print('real marked',D-2*K,'or more','untouched blocks',N//81-2*D,'or more')
assert M/N>(N*l-A*M)+F(K,9*B)
assert (N*l-A*M)+F(N,9*B)<F(1,10**10)
assert D*100<3*N
assert 100*((-47*A)%N+D)<36*N
assert N*L-A*m>0
