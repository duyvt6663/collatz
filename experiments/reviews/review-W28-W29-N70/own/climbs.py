"""Referee check: lower bounds on R(l,h) and L(l,h) at levels beyond the exhaustive range.
Test set: every row of Barina's path-record table, and the families 2^k-1 (3<=k<=128) and
a*2^(k-5)-1 (12<=k<=128, 24<=a<=32).  Every retained crossing z on these paths (z in P_l,
l = bit length of z) is used as a start: follow the path from z, stopped at the first
positive-time value <= 2^l, and record the first retained input at each higher level.
Each arrival found is a genuine member of A(l,h), so the counts are LOWER bounds on R(l,h).
Arrivals with 2^(l+h) >= 3^l are late-only by W28's cutoff (checked separately); for the
others an exact backward search decides whether some route of length <= l-1 exists.
Usage: python3 -I climbs.py records.html"""
import re, sys
from bisect import bisect_right
from collections import defaultdict

def T(x): return (3*x+1)//2 if x&1 else x//2

def inP(v):
    if v<=1 or not v&1: return False
    l=v.bit_length(); B=1<<l
    w=3*v+1
    while not w&1: w>>=1
    if w<=B: return False
    y=v
    for _ in range(l):
        y=T(y)
        if y<=B//2: return False
    return True

def stopped_arrivals(z):
    l=z.bit_length(); B=1<<l; out={}; v=z; t=0
    while True:
        v=T(v); t+=1
        if v<=B: return out
        m=v.bit_length()
        if m>l and m not in out and inP(v): out[m]=(v,t)

def has_early_route(y,l):
    B=1<<l; target=y.bit_length(); stack=[(y,0)]; nodes=0
    while stack:
        v,d=stack.pop(); nodes+=1
        if nodes>2_000_000: raise RuntimeError('backward search too large')
        if d==l-1: continue
        preds=[2*v]
        if (2*v-1)%3==0 and ((2*v-1)//3)&1: preds.append((2*v-1)//3)
        for p in preds:
            if p<B:
                if p.bit_length()==l and inP(p):
                    a=stopped_arrivals(p).get(target)
                    if a and a[0]==y and a[1]<=l-1: return True
            else:
                rem=l-2-d
                if p*2**rem < B*3**rem: stack.append((p,d+1))
    return False

def path_info(x):
    p=[x]
    while x!=1: x=T(x); p.append(x)
    n=len(p)
    ret=[False]*n
    for i,v in enumerate(p):
        if v&3==3:
            l=v.bit_length()
            if p[i+1]>1<<l and i+l<n and min(p[i+1:i+l+1])>1<<(l-1): ret[i]=True
    return p,ret

def main(html):
    rows=[tuple(map(int,r)) for r in re.findall(r'<tr><td>([0-9]+)</td><td>([0-9]+)</td><td>([0-9]+)</td>',open(html).read())]
    starts=[x for i,x,m in rows if x>2]
    starts+=[(1<<k)-1 for k in range(3,129)]
    starts+=[(a<<(k-5))-1 for k in range(12,129) for a in range(24,33)]
    arrivals=defaultdict(dict); zs=set()
    for x in starts:
        p,ret=path_info(x)
        bylevel=defaultdict(list)
        for i,v in enumerate(p):
            if ret[i]: bylevel[v.bit_length()].append(i)
        for i,z in enumerate(p):
            if not ret[i] or z in zs: continue
            zs.add(z); l=z.bit_length(); B=1<<l
            j=i+1
            while p[j]>B: j+=1          # stop index (path reaches 1, so this ends)
            m=l+1
            while m in bylevel:
                idx=bylevel[m]; q=bisect_right(idx,i)
                if q==len(idx) or idx[q]>=j: break
                y=p[idx[q]]; arrivals[(l,m-l)].setdefault(y,idx[q]-i); m+=1
    print('records rows',len(rows),'(rows',rows[0][0],'..',rows[-1][0],') paths',len(starts),'retained crossings used',len(zs))
    viol=[]; near=[]; early_cut_bad=0
    for (l,h),ys in sorted(arrivals.items()):
        R=len(ys); high=2**(l+h)>=3**l
        if high and any(t<=l-1 for t in ys.values()): early_cut_bad+=1
        if R*2**h>2**l: viol.append(('W25',l,h,R))
        if l>32 and R*2**h*8>2**l:
            L=R if high else sum(not has_early_route(y,l) for y in ys)
            lim=2**(l-h) if high else 2**(l-h-1)
            near.append((l,h,R,L,lim))
            if L>lim: viol.append(('revisedL',l,h,L))
    print('pairs (l,h) found:',len(arrivals),'; with l>32:',sum(l>32 for l,h in arrivals),'; max l:',max(l for l,h in arrivals))
    print('early-route found where cutoff says impossible:',early_cut_bad)
    print('pairs with l>32 within a factor 8 of 2^(l-h)  (l,h,R_found,L_found,revised limit):')
    for r in near: print('  ',r)
    print('max over pairs with l>32 of R_found*2^h/2^l:',max((len(ys)*2**h/2**l,l,h,len(ys)) for (l,h),ys in arrivals.items() if l>32))
    print('max h-l:',max((h-l,l,h) for l,h in arrivals))
    print('violations:',viol)

if __name__=='__main__': main(sys.argv[1])
