"""Group W23's possible windows by the two heights at each end."""
from fractions import Fraction as F
import overlap as w


def kind(a,b):
    return 2*int(a>0)+int(b>0)


def costs(z,r,p,q,n,cap,fees):
    phi=w.potential()
    top=len(phi)-2
    phi+=[w.MAX]*n
    f=[(z+i*p)//q for i in range(n+1)]
    inc=[b-a for a,b in zip(f,f[1:])]
    D=F(69315,100000)
    x=F(r,q)
    width=cap*w.UNIT*(D*F(r-z,q)*(1+D*x+(1-D)*x*x)+F(12,q))
    def capacity(h):
        m=1+width//2**(f[-1]+1-h)
        return (2*m+2)//3
    bits=160
    assert (top+1)*2**(top+f[-1])*(1+int(width)) < 2**bits
    assert top<n
    mask=(1<<(bits*2*w.MAX))-1
    out=[0]*16
    # Terminal pair classes. The index of each polynomial coefficient equals
    # MAX + the sum of raw destination costs minus the final potential.
    for tail in range(4):
        last=[]
        for H in range(top+f[-1]-n+1):
            c=w.MAX+fees[z,n][H]-phi[H]
            last.append(capacity(H)<<(bits*c))
        rows=[sum(v for H,v in enumerate(last[:h+inc[-1]]) if kind(h,H)==tail)
              for h in range(top+f[-2]-(n-1)+1)]
        for j in range(n-1,1,-1):
            new=[]
            prefix=0
            for H,v in enumerate(rows):
                prefix+=(v<<(fees[z,j][H]*bits))&mask
                if H>=inc[j-1]-1:
                    new.append(prefix)
            rows=new
        assert len(rows)==top+inc[0]
        for h in range(top+1):
            for H in range(h+inc[0]):
                out[4*kind(h,H)+tail]+=rows[H]<<(bits*(phi[h]+fees[z,1][H]))
    result=[]
    for poly in out:
        data=((poly&mask)>>(bits*w.MAX)).to_bytes(w.MAX*20,'little')
        result.append([int.from_bytes(data[k:k+20],'little') for k in range(0,len(data),20)])
    return result


def score(hist,size,credit):
    spread=max(credit)-min(credit)
    stop=w.MAX-spread
    total=stop*size
    fills={}
    for t,row in enumerate(hist):
        d=credit[t//4]-credit[t%4]
        for i,count in enumerate(row[:stop-d]):
            if count:fills[i+d]=fills.get(i+d,0)+count
    for fee in sorted(fills):
        used=min(size,fills[fee])
        total-=used*(stop-fee)
        size-=used
        if not size:break
    return total


def generate(row):
    a,b,p,q,n,_,_,cap=row
    fees=w.allocate(p,q,n,True)
    w.audit(p,q,n,fees)
    return [(r-z,costs(z,r,p,q,n,cap,fees)) for z,r in w.cells(p,q,n)]


def certify(row):
    if not __debug__:
        raise RuntimeError("Use assertions")
    a,b,p,q,n,_,_,cap=row
    credit,base,tipped,goal={
        41:([0,-64,96,-16],161149695658246,161987869099237,2323),
        44:([-16,-32,64,0],316182846936499,317232159410064,27387)
    }[n]
    data=generate(row)
    assert sum(score(hist,s,[0]*4) for s,hist in data)==base
    assert sum(score(hist,s,credit) for s,hist in data)==tipped
    total=tipped-n*(max(credit)-min(credit))
    w.verify(row,goal,[total])
    print(n,total,float(w.limit(p,q,n,total)),goal,flush=True)
    return goal


if __name__=="__main__":
    for row in w.ROWS:
        certify(row)
