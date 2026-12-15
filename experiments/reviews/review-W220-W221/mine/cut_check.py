"""Independent check of W220 sections 2-3: base path, lifts, and the comparison values at the cut.
Different method from W221's proof.py: integer (s,h,v) bookkeeping, an iterative stack, and a
second enumeration with NO pruning (depth bound only) to confirm the cut list."""
from fractions import Fraction as F
from math import log2, ceil, log
import sys
P='1101101101101011011011010110110101101'; Q='11111111111011100011111001100001100'
X0=128776921083
def T(v): return (3*v+1)//2 if v&1 else v//2
def path(v,n):
    out=[v]
    for _ in range(n): out.append(T(out[-1]))
    return out
p=path(X0,37); U0=(3*X0+11)//4; q=path(U0,35)
w=''.join(str(x&1) for x in p[:-1]); wq=''.join(str(x&1) for x in q[:-1])
H0,Z0=p[36],p[37]
print('X0',X0,'U0',U0,'H0',H0,'Z0',Z0)
print('word P ok',w==P,'word Q ok',wq==Q,'U0 reaches Z0',q[-1]==Z0,'00 in P',('00' in P),'00 in Q',('00' in Q))
print('odd counts',P.count('1'),Q.count('1'),'H odd',H0&1)
print('min prefix multiplier of P',min(F(3**P[:i].count('1'),2**i) for i in range(1,38)))
# lifts for many t, generic: H and Z affine in t
ok=all(path(X0+(t<<37),37)[-2:]==[H0+2*3**23*t,Z0+3**24*t] and path((3*(X0+(t<<37))+11)//4,35)[-1]==Z0+3**24*t for t in range(0,400))
print('lifts t<400 ok',ok)
# rational coefficients: state = M*(X-1)+r
MH=F(3**23,2**36); MZ=F(3**24,2**37)
def tree(root,M0,hmax,stop):
    """iterative enumeration; stop(s,h,r) decides pruning (in addition to v%3==0 and h==hmax)."""
    stack=[(root,0,0)]; nodes=0; bad=0; cuts=[]; maxh_branch=-1
    r0=root-M0*(X0-1)
    while stack:
        v,s,h=stack.pop(); nodes+=1
        M=M0*F(2**s,3**h); r=v-M*(X0-1)
        if not (M>=1 and r>0): bad+=1
        if h==hmax:
            cuts.append((s,r,M)); continue
        if stop(s,h,r) or v%3==0: continue
        maxh_branch=max(maxh_branch,h)
        stack.append((2*v,s+1,h))
        if v%3==2: stack.append(((2*v-1)//3,s+1,h+1))
    return nodes,bad,cuts,maxh_branch
# (a) W221's pruning rules re-implemented
nz,bz,_,mz=tree(Z0,MZ,99,lambda s,h,r: s==34 or (r+1)*F(2,3)**(34-s)>8)
print('Z: nodes',nz,'violations of M>=1,r>0',bz,'max h at a branching node',mz)
nh,bh,cuts,mh=tree(H0,MH,23,lambda s,h,r: (r+1)*F(2,3)**(23-h)>9)
small=sorted((s,int(r),int(M)) for s,r,M in cuts if r<=8)
print('H: nodes',nh,'violations',bh,'max h at a branching node',mh,'cuts r<=8',small,
      'all cut r integral',all(r.denominator==1 for _,r,_ in cuts),'min cut r>8 count',sum(1 for _,r,_ in cuts if r>8))
# r <= 6M and r <= 7M invariants
def ratio(root,M0,hmax,stop):
    stack=[(root,0,0)]; worst=F(0)
    while stack:
        v,s,h=stack.pop(); M=M0*F(2**s,3**h); r=v-M*(X0-1); worst=max(worst,r/M)
        if h==hmax or stop(s,h,r) or v%3==0: continue
        stack.append((2*v,s+1,h))
        if v%3==2: stack.append(((2*v-1)//3,s+1,h+1))
    return worst
print('max r/M on Z tree',float(ratio(Z0,MZ,99,lambda s,h,r: s==34 or (r+1)*F(2,3)**(34-s)>8)),
      'max r/M on H tree',float(ratio(H0,MH,23,lambda s,h,r: (r+1)*F(2,3)**(23-h)>9)))
# (b) NO pruning except depth: every node with s<=S, both roots
def unpruned(root,M0,S,hmax):
    stack=[(root,0,0)]; n=0; minM=None; minr=None; smallcuts=set(); minv_minus=None
    while stack:
        v,s,h=stack.pop(); n+=1
        M=M0*F(2**s,3**h); r=v-M*(X0-1)
        minM=M if minM is None else min(minM,M); minr=r if minr is None else min(minr,r)
        if h==hmax:
            if r<=8: smallcuts.add((s,int(r),int(M)))
            continue
        if s==S or v%3==0: continue
        stack.append((2*v,s+1,h))
        if v%3==2: stack.append(((2*v-1)//3,s+1,h+1))
    return n,minM,minr,sorted(smallcuts)
S=int(sys.argv[1]) if len(sys.argv)>1 else 52
n,mM,mr,sc=unpruned(Z0,MZ,34,99)
print('Z unpruned through 34 steps: nodes',n,'min M',float(mM),'min r',float(mr))
n,mM,mr,sc=unpruned(H0,MH,S,23)
print(f'H unpruned through s<={S} (stop at h=23): nodes',n,'min M',float(mM),'min r',float(mr),'cuts r<=8',sc)
# small orbits and the cut-value argument
orb={}
for a in range(1,6):
    o=[a]
    for _ in range(12): o.append(T(o[-1]))
    orb[a]=o
print('orbits 1..5 union',sorted(set(x for o in orb.values() for x in o)))
for cut in (1,3,5):
    reach=[a for a in range(1,6) if cut in orb[a]]
    print('cut',cut,'reached from',reach)
al=log2(3); mu=log(4/3)/log(1.5)
print('alpha/(2+mu)',al/(2+mu),'alpha-1',al-1, '1/(2+mu)',1/(2+mu))
