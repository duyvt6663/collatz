"""Optional exhaustive list of shapes after Hercher filters (not needed by certificate.py)."""
import sys
from bisect import bisect_right
from calibration import F, E, D, L, U, geom, hercher
from certificate import neighbors, X, ranges, cuts, bounds, ranks, load

def strip(m,units):
    # Coordinates i,j of (K,P) in a unimodular basis bracketing delta.
    X0=units<<60
    p,q,r,s=neighbors(79*10**20)
    C=int(F("1.4784")*m*E**m)
    eps=m/(X0*L)
    imin=int(-s*eps)-1
    imax=int(C*(r-D*s))
    jmax=int(C*(E*q-p)+q*eps)
    scale=10**90
    lo=int(D*scale)
    hi=int(E*scale)+1
    width=int(scale*eps)+1
    for j in range(1,jmax+1):
        for i in range(max(imin,(-j*s)//q+1), min(imax,(C-j*s)//q)+1):
            k,P=i*q+j*s,i*p+j*r
            if P*scale<=lo*k or P*scale-hi*k>=width: continue
            assert P>E*k
            assert (P-D*k)*U*X0<m
            yield k,P

def steps(m,X0):
    # Each bound turns on as soon as K is large enough. Work in units of Lambda.
    events=[(1,min(F(m,3*(704<<60)),F(97*m,162*X0)))]
    for s in range(1,m+1):
        for h in range(X0.bit_length(),151):
            if (1<<h)*97<=162*X0: continue
            k=-((-h*m*geom(s))//s)
            front=F(97*(m-s)+73,162*X0) if m-s>=2 else F(m-s,X0)
            events.append((k,front+F(1,2**h-1)+F(s-1,3**(h-1))))
    useful=[]
    for k,b in sorted(events):
        if not useful or useful[-1][1]>b: useful.append((k,b))
    return list(zip(*useful))

def check(units,out):
    lean={tuple(map(int,l.split()[:2])) for l in open('lean.txt')}
    fs=bounds({k:v for k,v in load().items() if k in lean})
    for m in range(92,112):
        floor=hercher(m,units)
        ctr=[0]*len(ranges)
        thresholds,lim=steps(m,units<<60)
        total=0
        remaining=[]
        for k,P in strip(m,units):
            total+=1
            if k<floor: continue
            gap=(P-k*E)*L
            if gap>=lim[bisect_right(thresholds,k)-1]: continue
            i=bisect_right(cuts,k)-1
            ctr[i]+=1
            remaining.append((k,P,i))
        for i,v in enumerate(ctr):
            if v:
                a,b,g=ranges[i]
                assert sum(F(1,1<<h) for h in ranks(fs,m,a))<g
        print(units,m,total,len(remaining),*ctr)
        if out:
            for k,P,i in sorted(remaining):
                print(units,m,k,P,i+1,file=out)

if __name__=='__main__':
    assert __debug__
    out=open(sys.argv[1],'w') if len(sys.argv)>1 else None
    if out: print('# units m K P excluded_by_interval',file=out)
    for units in (2048,2075): check(units,out)
    if out: out.close()
