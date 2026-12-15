"""Referee's independent paired inverse search for W229/W232 (exact, Fractions).
Differences from the author's bounds.py:
 * rival forms are built directly from rival groups (no E recurrence); E is only read off;
 * integrality/parity is a residue class of H mod 2*3^m (orig AND rival, simultaneously);
 * the height test is EXACT feasibility: choose the largest admissible Y = min(original states)-1
   and intersect all pairwise linear constraints into an interval of H, then look for H in the class;
 * every rival state is tagged with its inverse depth; states deeper than WINDOW are NOT used
   (if a branch survives past the window the 68-step claim fails and we flag it);
 * crossing (e<0) and rival-exhaustion (u<=Y while d>=0) are tested by the same exact feasibility;
 * sign parameter sg: T(odd x)=(3x+sg)/2  (sg=+1 Collatz, sg=-1 the 3n-1 map).
Usage: python3 search.py R_num R_den b [sg] [window] [maxdepth]
"""
import sys
from fractions import Fraction as F
from math import floor, ceil

Rn,Rd,b=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
sg=int(sys.argv[4]) if len(sys.argv)>4 else 1
WINDOW=int(sys.argv[5]) if len(sys.argv)>5 else 68
MAXDEPTH=int(sys.argv[6]) if len(sys.argv)>6 else 40
R=F(Rn,Rd)

def ev(f,H): return f[0]*H+f[1]

def interval(lo,hi,f,g,mult,add):
    # constraint f(H) <= mult*(g(H)-1)+add
    A=f[0]-mult*g[0]; B=mult*(g[1]-1)+add-f[1]
    if A>0: hi=min(hi,B/A) if hi is not None else B/A
    elif A<0: lo=max(lo,B/A)
    elif B<0: return None,None,False
    return lo,hi,True

class Node:
    __slots__=('v','u','s','sp','mins','opk','rpk','res','mod','lo','hi','hist')

def feasible_H(lo,hi,res,mod):
    lo2=max(lo,F(101))
    if hi is not None and hi<lo2: return None
    # least H>=lo2 with H==res mod mod
    h=ceil(lo2); h+= (res-h)%mod
    if hi is not None and h>hi: return None
    return h

def add_constraints(node_lo,node_hi,mins,opk,rpk,new_mins,new_opk,new_rpk):
    lo,hi=node_lo,node_hi
    allmins=mins+new_mins
    for g in new_mins:
        # g(H)-1 >= 100 ;  H <= R*(g-1)  ; old peaks vs new min
        lo,hi,ok=interval(lo,hi,(F(0),F(100)),g,1,0)
        if not ok: return None
        lo,hi,ok=interval(lo,hi,(F(1),F(0)),g,R,0)
        if not ok: return None
        for f in opk:
            lo,hi,ok=interval(lo,hi,f,g,6,0)
            if not ok: return None
        for f in rpk:
            lo,hi,ok=interval(lo,hi,f,g,72,b)
            if not ok: return None
    for f in new_opk:
        for g in allmins:
            lo,hi,ok=interval(lo,hi,f,g,6,0)
            if not ok: return None
    for f in new_rpk:
        for g in allmins:
            lo,hi,ok=interval(lo,hi,f,g,72,b)
            if not ok: return None
    if hi is not None and hi<lo: return None
    return lo,hi

def classes(forms,res,mod):
    """refine residue class of H (mod -> 3*mod) so every form is an odd integer; return list of residues mod 3*mod"""
    out=[]
    M=3*mod
    for i in range(3):
        r=res+i*mod
        ok=True
        for f in forms:
            x=ev(f,F(r))
            if x.denominator!=1 or x.numerator%2==0: ok=False;break
            # invariance check: value at r+M differs by an even integer
            y=ev(f,F(r+M))-x
            assert y.denominator==1 and y.numerator%2==0
        if ok: out.append(r)
    return out,M

stats=dict(rows=[],maxsp=0,mind=99,d1=set(),escape=0,cross_feasible=0,rival_exhaust=0,e7_survive=0,witness_max=0,crossings_tested=0)
H0=(F(1),F(0)); Z0=(F(3,2),F(sg,2))
root=Node(); root.v=Z0; root.u=Z0; root.s=0; root.sp=0
root.mins=[H0]; root.opk=[]; root.rpk=[]; root.res=1; root.mod=2; root.lo=F(101); root.hi=None; root.hist=()
level=[root]; counts=[]
for depth in range(1,MAXDEPTH+1):
    nxt=[]
    for nd in level:
        for k in ([1] if depth==1 else [1,2]):
            v2=(nd.v[0]*2**k/3,(nd.v[1]*2**k-sg)/3)
            onew_states=[v2] if k==1 else [(nd.v[0]*2,nd.v[1]*2),v2]
            new_opk=[] if depth==1 else onew_states    # first group lands on H (<=9Y/8), peaks after
            new_mins=[] if depth==1 else [v2]          # positive-date states > Y (valid while e>=0)
            d=nd.sp-nd.s
            for l in range(1,k+14-d):
                e=d+l-k
                if depth==1 and l==1: continue          # rival's last input is even
                u2=(nd.u[0]*2**l/3,(nd.u[1]*2**l-sg)/3)
                rst=[(nd.u[0]*2**i,nd.u[1]*2**i,nd.sp+i) for i in range(1,l)]+[(u2[0],u2[1],nd.sp+l)]
                inwin=[(a,c) for a,c,t in rst if t<=WINDOW]
                escaped=len(inwin)<len(rst)
                if e<0:
                    # crossing: original v2 may be the start (no >Y requirement for it), rival continues
                    stats['crossings_tested']+=1
                    cl,M=classes([v2,u2],nd.res,nd.mod)
                    r=add_constraints(nd.lo,nd.hi,nd.mins,nd.opk,nd.rpk,[],new_opk,inwin)
                    if r and any(feasible_H(r[0],r[1],c,M) is not None for c in cl):
                        stats['cross_feasible']+=1
                    continue
                cl,M=classes([v2,u2],nd.res,nd.mod)
                if not cl: continue
                r=add_constraints(nd.lo,nd.hi,nd.mins,nd.opk,nd.rpk,new_mins,new_opk,inwin)
                if r is None: continue
                cl=[c for c in cl if feasible_H(r[0],r[1],c,M) is not None]
                if not cl: continue
                if escaped: stats['escape']+=1
                if e>=7: stats['e7_survive']+=1
                for c in cl:
                    ch=Node(); ch.v=v2; ch.u=u2; ch.s=nd.s+k; ch.sp=nd.sp+l
                    ch.mins=nd.mins+new_mins; ch.opk=nd.opk+new_opk; ch.rpk=nd.rpk+inwin
                    ch.res=c; ch.mod=M; ch.lo,ch.hi=r; ch.hist=nd.hist+((k,l),)
                    nxt.append(ch)
    # rival exhaustion test on retained rows: could u be a pool start (u <= Y) ?
    for ch in nxt:
        lo,hi,ok=ch.lo,ch.hi,True
        for g in ch.mins:
            lo,hi,ok=interval(lo,hi,ch.u,g,1,0)
            if not ok: break
        if ok and (hi is None or hi>=lo) and feasible_H(lo,hi,ch.res,ch.mod) is not None:
            stats['rival_exhaust']+=1
        dd=ch.sp-ch.s
        stats['mind']=min(stats['mind'],dd); stats['maxsp']=max(stats['maxsp'],ch.sp)
        if dd==1: stats['d1'].add((depth,str(ch.v[0]),str(ch.u[1]-2*ch.v[1])))
    for nd2 in [root] if depth==1 else []:
        stats['witness_max']=max(stats['witness_max'],0+1+7-0)
    for ch in nxt:
        for k2 in [1,2]:
            stats['witness_max']=max(stats['witness_max'],ch.sp+k2+7-(ch.sp-ch.s))
    counts.append(len(nxt)); level=nxt
    if not nxt: break
print('R',R,'b',b,'sign',sg,'window',WINDOW)
print('counts',counts,'total',sum(counts))
print('empty at depth',len(counts) if counts and counts[-1]==0 else None)
for kk in ['witness_max','maxsp','mind','escape','cross_feasible','crossings_tested','rival_exhaust','e7_survive']:
    print(kk,stats[kk])
print('d==1 rows (depth, orig slope, E)',sorted(stats['d1']))
if level:
    ex=level[0]; print('example surviving history (k,l):',ex.hist[:12],'... lo',float(ex.lo),'hi',ex.hi and float(ex.hi))
