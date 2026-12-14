"""W27, tighter end effects, N64 and a second choice of reference level."""
from certificate import w, show
from fractions import Fraction as F
import pair_flow as pair

V = (0,-64,96,-16)
a,b,p,q,n,_,_,cap=w.ROWS[0]
T=w.MAX
d=max(V)-min(V)

def remove(z,r,fees,hist):
    """Partition forbidden paths by start of their first 35-zero run."""
    f=[(z+j*p)//q for j in range(n+1)]
    phi=w.potential()
    top=len(phi)-2
    phi += [T]*n
    x=F(r,q)
    c=F(69315,100000)
    width=cap*w.UNIT*(c*F(r-z,q)*(1+c*x+(1-c)*x*x)+F(12,q))
    for start in range(n+2-35):
        def visit(word,cost):
            i=len(word)
            if i==n+1:
                if cost<T:
                    j=4*pair.kind(*word[:2])+pair.kind(*word[-2:])
                    slots=1+width//2**(f[n]+1-word[-1])
                    hist[j][cost]-=slots-slots//3
                    assert hist[j][cost]>=0
                return
            if start<=i<start+35:
                choices=(0,)
            else:
                hi=top+1 if not i else word[-1]+f[i]-f[i-1]
                choices=range(int(i==start-1),hi)
            for h in choices:
                new=0 if not i else cost+phi[word[-1]]-phi[h]+fees[z,i][h]
                if new<T: visit(word+[h],new)
        visit([],0)

def report(label,j,tail):
    bound=w.limit(p,q,n,j+2*n*T-tail)
    print(label,j,show(bound,12),flush=True)
    return bound

def phase_credit(z,size,hist):
    # Let credits depend on whether the transition allows a rise.
    weights=((0,-64,72,-29),(0,-64,110,-3))
    first=weights[(z+p)//q-1]
    last=weights[(z+n*p)//q-(z+(n-1)*p)//q-1]
    stop=T-174
    counts={}
    for j,row in enumerate(hist):
        change=first[j//4]-last[j%4]
        for c,x in enumerate(row[:stop-change]):
            if x:
                counts[c+change]=counts.get(c+change,0)+x
    total=stop*size
    for c in sorted(counts):
        take=min(size,counts[c])
        total-=take*(stop-c)
        size-=take
        if not size: break
    return total


if __name__=='__main__':
    assert __debug__
    fees=w.allocate(p,q,n,True)
    w.audit(p,q,n,fees)
    old=trim=lower=tilt=0
    for z,r in w.cells(p,q,n):
        hist=pair.costs(z,r,p,q,n,cap,fees)
        old+=pair.score(hist,r-z,V)
        tilt+=phase_credit(z,r-z,hist)
        remove(z,r,fees,hist)
        trim+=pair.score(hist,r-z,V)
        hist=pair.costs(z,r,p,q,n,2322,fees)
        lower+=pair.score(hist,r-z,V)
    assert old==161987869099237
    w.verify(w.ROWS[0],2323,[old-n*d])
    report('W27',old,2*n*T+n*d)
    report('referee',old,2*n*T-d)
    # q = K so use all windows on the circle
    assert 2*p>a+p
    report('cyclic',old,0)
    report('cyclic N64',trim,0)
    report('cyclic D=2322',lower,0)
    assert tilt==162011946060831 and trim==161988204496418
    report('cyclic phase credit',tilt,0)
