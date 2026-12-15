"""Referee brute force: every cutoff Y in [Ylo,Yhi], every odd H in (Y, 9Y/8] with d_Y(H)=j<=N-1.
Checks W229 (rival peak in last 68 steps >= 72Y+188, or 72Y+242 when H<=1.02Y) on EVERY route of length <= j
from a start <= Y to Z=T(H), under the W229 hypothesis (some shortest path to H has its last 62 states <= 6Y),
and W232's first-return statements on every such route. sign sg: T(odd x)=(3x+sg)/2.
Usage: python3 brute.py Ylo Yhi N sg"""
import sys
from collections import defaultdict
Ylo,Yhi,N,sg=map(int,sys.argv[1:5])
def T(x): return (3*x+sg)//2 if x&1 else x//2
traj=[None]
occ=defaultdict(list)
for x in range(1,Yhi+1):
    t=[x]
    for _ in range(N): t.append(T(t[-1]))
    traj.append(t)
    for i,v in enumerate(t): occ[v].append((x,i))
stats=defaultdict(int); worst={}
viol=[]
nohyp_minpeak=None
for Y in range(Ylo,Yhi+1):
    for H in range(Y+1,(9*Y)//8+1):
        if H%2==0: continue
        lst=[(x,i) for x,i in occ.get(H,()) if x<=Y]
        if not lst: stats['H unreached by N']+=1; continue
        j=min(i for x,i in lst)
        if j>N-1: stats['j>=N']+=1; continue
        Z=T(H)
        stats['H reached (j<N)']+=1
        if j>=17: stats['H reached with j>=17']+=1
        stats['j max']=max(stats.get('j max',0),j)
        routes=[(x,i) for x,i in occ.get(Z,()) if x<=Y and i<=j]
        if not routes: continue
        stats['loss (any)']+=1
        origs=[x for x,i in lst if i==j]
        hyp=any(all(traj[x][i]<=6*Y for i in range(max(0,j-61),j+1)) for x in origs)
        # loss without hypothesis: min over routes of whole-route peak / Y
        mp=min(max(traj[x][:i+1]) for x,i in routes)/Y
        if nohyp_minpeak is None or mp<nohyp_minpeak[0]: nohyp_minpeak=(mp,Y,H,j)
        if not hyp: continue
        rows=[('9/8',188)]+([('1.02',242)] if 50*H<=51*Y else [])
        for name,extra in rows:
            L=72*Y+extra
            stats['loss with hypothesis '+name]+=1
            for x,r in routes:
                seg=traj[x][max(0,r-68):r+1]
                pk=max(seg)-72*Y
                key=name
                if key not in worst or pk<worst[key][0]: worst[key]=(pk,Y,H,j,x,r)
                if pk<extra: viol.append(('W229',name,Y,H,j,x,r,pk)); continue
                b=traj[x]
                p=max(i for i in range(max(0,r-68),r+1) if b[i]>=L); A=b[p]; tau=r-p
                ok=(A%2==0 and A<2*L and 6<=tau<=68 and all(2*Y<b[i]<L for i in range(p+1,r))
                    and all(b[i]>4*Y for i in range(p+1,r-1)) and b[r-1]==3*H+1)
                stats['routes checked '+name]+=1
                stats['tau min '+name]=min(stats.get('tau min '+name,999),tau)
                stats['tau max '+name]=max(stats.get('tau max '+name,0),tau)
                if not ok: viol.append(('W232',name,Y,H,j,x,r,tau))
print('Y range',Ylo,Yhi,'N',N,'sign',sg)
for k in sorted(stats): print(k,stats[k])
print('min over loss cases (no ceiling hypothesis) of route peak/Y:',nohyp_minpeak)
print('worst (peak-72Y, Y, H, j, start, length) under hypothesis:',worst)
print('violations',len(viol)); print(viol[:20])
