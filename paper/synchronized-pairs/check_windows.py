"""Exact checks for correction-weighted windows. Run with Python 3.9+.

The fixed-lag tests are in Section 27. The twelve rational certificates
and their associated probability bounds are in Appendix A.
"""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# z, width, base, low price, high price, row bound, maximum occupation
ROWS = [
    (8400, 53, '1.00994', '.745', '1.38', '1.7876', '.48'),
    (8400,106, '1.01136', '.662','1.146', '1.7876', '.76'),
    (8660, 53, '1.00923', '.790', '1.37', '1.8201', '.43'),
    (8660,106, '1.00994', '.745','1.142', '1.8201', '.70'),
    (8400,159, '1.01349', '.555','1.062', '1.7876', '.92'),
    (8400,212, '1.01848', '.367','1.019', '1.7876', '.99'),
    (8660,159, '1.01136', '.662','1.072', '1.8201', '.86'),
    (8660,212, '1.01491', '.493','1.039', '1.8201', '.95'),
    (8800, 53, '1.00852', '.838','1.311', '1.8379', '.40'),
    (8800,159, '1.00994', '.745','1.068', '1.8379', '.82'),
    (8800,212, '1.01207', '.624','1.041', '1.8379', '.93'),
    (8800,106, '1.00923', '.790','1.135', '1.8379', '.66'),
]
Q = F('1.5')
lo, hi = -480, 1020

def propose(row):
    """Approximation only. No floating point tests are used in verify."""
    z, width, b, low, high, bound, cap = row
    v = float(b)
    slope = v/1.499
    target = float(bound)-.00005
    a, d = v**(-53)/target, v**31/target
    n = hi-lo
    f = [1.]*(n+84)
    # Negative indices are the left padding.
    rows = [(i-53,i+31,i+1,d*float(high if -2<=i+lo<=width else low))
            for i in range(n)]
    for j in range(30000):
        g = [max(1.,slope*f[r],a*f[p]+c*f[q]) for p,q,r,c in rows]
        if j%100==99 and all(t<=s*1.0000001 for s,t in zip(f,g)):
            return [round(t*10**10) for t in g]
        f[:n] = g
    raise ArithmeticError(row)

def verify(row, entries):
    z, width, b, low, high, bound, cap = row
    v,c,y,L,h = map(F,(b,low,high,bound,cap))
    assert 1<v<Q and 0<c<1<y and 0<h<1
    assert L**10000*Q**31 < 2**z
    assert y**h.numerator*c**(h.denominator-h.numerator)>1
    assert len(entries)==hi-lo and min(entries)>=10**10
    def G(r):
        return entries[r-lo] if lo<=r<hi else 10**10
    a,d = v**(-53), v**31
    assert a+c*d<=L
    for r in range(lo-31,hi+53):
        p = y if -2<=r<=width else c
        assert v*G(r+1)<=Q*G(r), (row,r,'carry')
        assert a*G(r-53)+p*d*G(r+31)<=L*G(r), (row,r,'row')

def certificates():
    assert 2**84 < 3**53 and 3**530000 < 2**840031
    for row in sorted(ROWS):
        verify(row,propose(row))
        print("checked",row,flush=True)


def margins():
    # Lower bound by truncating 2 atanh(1/3).
    log2 = sum(F(2,k*3**k) for k in range(1,29,2))
    assert 1-F(5,4)/(2*log2) > F('.098')
    thresholds = [(2,2),(3,3),(4,4)]
    for z,values in [(8400,['.139','.019',None]),
                     (8660,['.181','.070','.015']),
                     (8800,['.209','.104','.042'])]:
        caps = {w//53:F(h) for a,w,*_,h in ROWS if a==z}
        assert set(caps)==set(range(1,5))
        for (beta,d),target in zip(thresholds,values):
            gain = (1+sum(2**(j-1)*(1-caps[j]) for j in range(1,d+1))
                    -beta/(2*log2))/2**d
            if target is not None:
                assert gain>F(target)
            print("code",z,"growth",beta,"lower estimate",float(gain))

@lru_cache(None)
def ceiling_price(k,beta):
    """Largest 3^k times a power of two not exceeding beta."""
    b = F(3**k,1)
    while b>beta:
        b /= 2
    while b*2<=beta:
        b *= 2
    return b

def finite_prices():
    # Check both endpoints for each nested band, including k=0.
    count=0
    for beta in map(F,('1','1.25','2','3','4')):
        for k in range(61):
            b=ceiling_price(k,beta)
            assert beta/2<b<=beta
            for r in range(-3,11):
                z=b*F(2)**(-r)
                for d in range(5):
                    w=2**d*(z<=beta)-sum(2**(j-1)*(beta/2**j<z<=beta)
                                         for j in range(1,d+1))
                    assert 0<=w*z<=b
                    count+=1
    print("nested band inequalities",count)

def orbit(start,steps):
    v=[start]
    J=[0]
    for _ in range(steps):
        u=v[-1]
        J.append(J[-1]+(u&1))
        v.append((3*u+1)//2 if u&1 else u//2)
    return v,J

def real_windows():
    # Finite examples include the usual period-two cycle. Use B=1 for
    # shell indexing. The resulting estimates are checked before taking limits.
    counts=Counter()
    for start in list(range(1,33))+[327,703,871,6171,8435,16235,(2**40-1)//3]:
        x,J=orbit(start,180)
        H=len(x)-1
        q=[F(1<<i,3**J[i]) for i in range(H+1)]
        assert all(x[i+1]*q[i+1]-x[i]*q[i]==(q[i]/3 if x[i]&1 else 0)
                   for i in range(H))
        assert sum(q[:-1])<=2*sum(q[i] for i in range(H) if x[i]&1)+q[H]
        windows=[]
        for i in range(H):
            if not x[i]&1: continue
            n=x[i].bit_length()+1
            if i+n>H: continue
            target=min(range(i,i+n+1),key=x.__getitem__)
            if n**4*x[target]<x[i]:
                assert q[i]*n**4<q[target]
                counts["drops"]+=1
                continue
            dates=[t for t in range(i,i+n) if x[t]&1]
            o=len(dates)
            assert (3**o)*(n**4)*q[i+n]*x[i+n]>=(1<<n)*q[i]*x[i]
            windows.append((i,n,dates))
            counts["windows"]+=1
        for beta,d in [(F(5,4),0),(F(2),2),(F(3),3),(F(4),4)]:
            seen=set()
            lhs=F()
            rhs=F()
            for i,n,dates in windows:
                for k,t in enumerate(dates):
                    assert J[t]-J[i]==k and (t,k) not in seen
                    seen.add((t,k))
                    z=F(3**k,1<<(t-i))
                    assert z==q[i]/q[t] and x[t]>=x[i]*z
                    w=2**d*(z<=beta)-sum(2**(j-1)*(beta/2**j<z<=beta)
                                         for j in range(1,d+1))
                    lhs+=q[i]*w/len(dates)
                    if z<=beta:
                        rhs+=q[t]*ceiling_price(k,beta)/len(dates)
                    counts["weighted edges"]+=1
            assert lhs<=rhs
    assert counts["windows"] and counts["drops"]
    print(dict(counts))

def agreement():
    # Force shared parity by lifting a residue. Include the end of the
    # common word and check the growth claim at every odd input.
    common=0
    for v in range(1,400,2):
        n=v.bit_length()+1
        for extra in (0,1,9):
            size=n+extra
            w=v+(1<<size)
            x,J=orbit(v,size)
            y,K=orbit(w,size)
            assert J==K and w>(1+(1<<(extra+1)))*v
            for i in range(size):
                assert (x[i]^y[i])&1==0
                z=F(3**J[i],1<<i)
                assert x[i]>=v*z and y[i]>=w*z
                common+=1
    print("common parity positions",common)

def choose_lag(first):
    """Return the best of 53 consecutive odd lags for 1.9-fold growth."""
    if not isinstance(first,int) or first<1:
        raise ValueError("first must be a positive integer")
    def price(k):
        u=3**k
        v=1<<(u.bit_length()-1)
        return F(u,v if 10*u<=19*v else 2*v)
    b,k=min((price(k),k) for k in range(first,first+53))
    assert F(19,20)<b<F(193,200)
    return k,b

def lag_shares(x,y,steps,k):
    """Start at x_b,y_b. Use exactly H-b=steps shortcut steps.
    Return exact shares of correction on the first path in four disjoint cases.
    For a cutoff, include the step at which the threshold is reached."""
    if min(x,y,steps,k)<1:
        raise ValueError("positive starting integers, length and lag required")
    a,J=orbit(x,steps)
    b,K=orbit(y,steps)
    counts=[0]
    for i in range(steps):
        counts.append(counts[-1]+((a[i]^b[i])&1))
    dates=[i for i in range(steps) if a[i]&1]
    if not dates:
        raise ValueError("the first path has no odd input")
    money=dict.fromkeys(('boundary','disagreement','growth','other'),F(0))
    for j,i in enumerate(dates):
        weight=F(1<<i,3**J[i])
        if j+k>=len(dates):
            name='boundary'
        else:
            t=dates[j+k]
            if counts[t+1]>counts[i]:
                name='disagreement'
            elif 10*a[t]>19*a[i] and 10*b[t]>19*b[i]:
                name='growth'
            else:
                name='other'
                assert K[t]-K[i]==J[t]-J[i]==k
                assert F(3**k,1<<(t-i))<=F(19,10)
        money[name]+=weight
    total=sum(money.values())
    return {name:mass/total for name,mass in money.items()}

def lag_tests():
    from math import gcd
    assert gcd(84,53)==1 and F(1,53)+F('.0031')<F('.022')
    assert F(19,20)**1000*2**22 < F(193,200)**1000
    for first in list(range(1,201))+[1000,10000]:
        k,b=choose_lag(first)
        assert first<=k<=first+52
    k,b=choose_lag(1)
    assert k==17
    examples=[(1,1+2**180,180),(2**120-1,2**120-1+2**130,120),
              (1,2,180),(8435,16235,45)]
    examples.extend((i,i+2**40,80) for i in range(1,100,2))
    seen=set()
    for x,y,n in examples:
        shares=lag_shares(x,y,n,k)
        assert sum(shares.values())==1 and shares['other']<=b
        seen.update(key for key,value in shares.items() if value)
    assert len(seen)==4
    print("53-lag blocks",202,"exact comparisons on pairs",len(examples),
          "first lag",k,"price",b)

def persistence_shares(x,y,steps,firsts):
    """List disjoint blocks by their first lags. Retain the same anchors."""
    firsts=sorted(firsts)
    if not firsts or any(v-u<53 for u,v in zip(firsts,firsts[1:])):
        raise ValueError("choose disjoint blocks of 53 consecutive lags")
    lags=[choose_lag(u)[0] for u in firsts]
    a,J=orbit(x,steps)
    b,_=orbit(y,steps)
    dates=[i for i in range(steps) if a[i]&1]
    if not dates:
        raise ValueError("no odd input")
    counts=[0]
    for i in range(steps):
        counts.append(counts[-1]+((a[i]^b[i])&1))
    lost=average=rich=total=F(0)
    for j,i in enumerate(dates):
        w=F(1<<i,3**J[i])
        total+=w
        if j+lags[-1]>=len(dates) or counts[dates[j+lags[-1]]+1]>counts[i]:
            lost+=w
            continue
        hits=sum(10*a[dates[j+k]]>19*a[i] and 10*b[dates[j+k]]>19*b[i]
                 for k in lags)
        average+=w*F(hits,len(lags))
        if 100*hits>len(lags):
            rich+=w
    assert average+lost>F(35,1000)*total
    assert 100*average<=total+99*rich
    return lost/total,average/total,rich/total

def persistence_tests():
    for n in (320,480):
        starts=[1,54,107,160]
        a,b,c=persistence_shares(2**n-1,2**n-1+2**n,n,starts)
        assert a<F(1,1000) and c==b==1-a
        a,b,c=persistence_shares(1,1+2**n,n,starts)
        assert c==b==0 and a>F(99,100)
        a,b,c=persistence_shares(1,2,n,starts)
        assert a==1 and b==c==0
    print("same initial times checked on six pairs with four lag blocks each")

def required_intervals(gap, squared_count, multiplicity, disagreements, first=1):
    """Lower bound for disjoint joint-growth intervals in the disjoint interval comparison.
    Assumes the cubic maximum, mark closure and both corrections < gap/4 at b.
    Check these inputs on the same pair and interval before applying the bound."""
    if any(type(v)!=int or v<1 for v in (gap,squared_count,multiplicity,first)):
        raise ValueError("positive integer parameters required")
    if type(disagreements)!=int or disagreements<0:
        raise ValueError("nonnegative integer disagreement count required")
    k,price=choose_lag(first)
    a=(F(9,8)*gap*(1-price))**3
    b=(F(3,4)*gap*(1-price))**3
    def possible(p):
        s=k+(k+1)*(disagreements+p)
        return squared_count*s**3>a and squared_count*multiplicity*s**2>b
    lo,hi=-1,1
    while not possible(hi):
        hi*=2
    while hi-lo>1:
        mid=(hi+lo)//2
        if possible(mid):
            hi=mid
        else:
            lo=mid
    assert possible(hi) and (hi==0 or not possible(hi-1))
    return k,hi

def capacity_tests():
    from math import isqrt
    # Choose exact cubes for C and the two exponents can be checked independently.
    for g in (1,100,10000,10**21):
        for nu in (1,3,10000):
            for m in (0,30,10**9):
                k,b=choose_lag(1)
                a=F(9,8)*g*(1-b)
                d=(F(3,4)*g*(1-b))**3/nu
                s=max(int(a)+1,isqrt(int(d))+1)
                p=max(0,s//(k+1)-m)
                assert required_intervals(g*10**6,10**18,nu,m)==(k,p)
    print("36 capacity checks, example",required_intervals(10**10,10**18,1,30))

if __name__=="__main__":
    certificates()
    margins()
    finite_prices()
    real_windows()
    agreement()
    lag_tests()
    persistence_tests()
    capacity_tests()
    print("All window checks passed")
