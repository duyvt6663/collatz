"""W92, W93 and W94 numeric checks. All decisions use integers or fractions."""
from fractions import Fraction as F
from math import ceil, floor, gcd
from collections import Counter

assert __debug__
N,A=217976794617,137528045312
B=2075<<60
E=F(N,3*B)
assert 0<E<F(1,10**10)
def log_recip(n):
    # log(n/(n-1)), with tail after 200 terms
    low=sum(F(1,i*n**i) for i in range(1,201))
    return low,low+F(1,201*(n-1)*n**200)
L,H=log_recip(2)
u,v=log_recip(3)
M,J=L+u,H+v
z0,z1=B*(N*L-A*J),B*(N*H-A*M)
def interval(a,b,scale=10**6):
    return f'[{floor(a*scale)}, {ceil(b*scale)}] / {scale}'
print('4z',interval(4*z0,4*z1))
phases=sorted(F(3**k,2**h) for h in range(81) for k in range(h+1)
              if 2**h<=3**k<3*2**h)
assert len(phases)==81
peak=max(sum(t/y for y in phases[i:]+[3*z for z in phases[:i]])
         for i,t in enumerate(phases))
assert peak/(1-F(81,3*B))<50
print('phase peak',interval(peak,peak/(1-F(81,3*B))))
print('blocks charged',N//81+1)
for K in (1053,484):
    # Find the two nearest odd counts by powers alone at every shift.
    floors=[next(k for k in range(h+1) if 3**(k+1)>2**h) for h in range(1,K+1)]
    ls=[F(k,h) for h,k in enumerate(floors,1)]
    rs=[F(k+1,h) for h,k in enumerate(floors,1)]
    p,q=max(ls).as_integer_ratio()
    a,b=min(rs).as_integer_ratio()
    assert q+b==K+1 and a*q-p*b==1
    rights=[]; lefts=[]
    for h,k in enumerate(floors,1):
        assert h*L-k*J>E and (k+1)*M-h*H>E
        rights.append(h/(h*L-k*J-E))
        lefts.append(h/((k+1)*M-h*H-E))
    R,T=ceil(max(rights)),ceil(max(lefts))
    # Encode each tail as a single integer numerator over its geometric denominator.
    pos=sum(3**(p*j//q) << (q-j) for j in range(q))
    neg=sum(3**(a-ceil(F(a*j,b))) << j for j in range(1,b+1))
    charge=(F(pos,2**q-3**p)+F(neg,3**a-2**b))/(1-E)
    C=ceil(charge)
    print('K',K,'neighbors',max(ls),min(rs),'charge',interval(charge,charge))
    counts=[]
    for V in (2**81,16*B):
        debit=50*(N//81+1)*F(B,V)+2*K+T+R
        lo,hi=(4*z0-debit)/C,(4*z1-debit)/C
        assert floor(lo)==floor(hi)
        print('  debit',debit,'strict bound',interval(lo,hi))
        counts.append(1+floor(lo))
    print('R L C',R,T,C,'lower bounds',*counts,'cap',len(range(K,N-K+1,K+1)))
K=1053
assert gcd(A,N)==1
D=min(abs((h*A+N//2)%N-N//2) for h in range(1,K+1))
base=[(-j*A)%N for j in range(82)]
assert all(r+D<=N for r in base)
slots=[i for i in range(1,81) if base[i]<N-A]
assert all(base[i]+D<=N-A for i in slots)
assert len(slots)==29 and 47 in slots and D<2**28
r=sorted(base[:81])+[N]
assert 100*max(y-x for x,y in zip(r,r[1:]))<3*N
print('D',D,'slots',len(slots))
print('real marked',D-2*K,'or more untouched blocks',N//81-2*D,'or more')

# At each length enumerate all odd counts, even if no prefix realizes them.
# Prefix correction bounded by E. Check candidate d against the full range
# for v/w, with the common future's correction difference in [-E,E].
gaps=[]
for h in range(1,83):
    k=next(c for c in range(h+1) if 3**(c+1)>2**h)
    gaps.extend([h*L-k*J,(k+1)*M-h*H])
assert min(gaps)>F(1,100)
print('min log gap lower endpoint',interval(min(gaps),min(gaps)))
paths=Counter({0:1})
eligible=[]; matches=Counter(); weight=0; cases=0
for j in range(1,82):
    nxt=Counter()
    for k in range(j+1):
        cases+=1
        mult=F(3**k,2**j)
        lo,hi=mult,mult/(1-E)
        ways=paths[k]+paths[k-1]
        if lo<=6 and hi>1: nxt[k]=ways
        if hi<=6 or lo>9+F(1,2*B): continue
        assert lo>F(6054,1000)
        eligible.append((j,k,lo,hi,ways))
        weight+=ways
        # d<=-1: y/v <= 1/(3(1-E)), incompatible with y>=v.
        assert 1/(3*(1-E))<1
        # d>=2: v/w <= hi/(9(1-E)), incompatible with v>w.
        assert hi/(9*(1-E))<1,(j,k)
        for d in (0,1):
            lower,upper=lo*(1-E)/3**d,hi/(3**d*(1-E))
            assert lower>F(1009,1000)
            if d==0: assert lower>6
            if d==1: assert 2<lower and upper<F(301,100)
            matches[d]+=1
    paths=nxt
print('j,k tested',cases,'crossing pairs',len(eligible),
      'with nonzero prefix count',sum(bool(t[4]) for t in eligible),'prefix words',weight)
print('y/w enclosure',interval(min(t[2] for t in eligible),max(t[3] for t in eligible)))
print('d counts (candidate pairs only)',sorted(matches.items()),'violations 0')
