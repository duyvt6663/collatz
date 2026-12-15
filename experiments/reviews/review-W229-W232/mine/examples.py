"""Referee check of the W230 examples, the lift, and W232's first return on them. Exact integers."""
import sys
from fractions import Fraction as F
sys.setrecursionlimit(10000)
def T(x): return (3*x+1)//2 if x&1 else x//2
def walk(x,n):
    s=[x]
    for _ in range(n): x=T(x); s.append(x)
    return s

def inverse_first_date(D,Y,nmax):
    """exhaustive inverse tree: least r<=nmax with a predecessor <=Y at depth r (None if none)"""
    level={D}; nodes=0
    for r in range(0,nmax+1):
        if any(w<=Y for w in level): return r,nodes
        new=set()
        for w in level:
            new.add(2*w)
            if (2*w-1)%3==0 and ((2*w-1)//3)&1: new.add((2*w-1)//3)
        nodes+=len(new); level=new
    return None,nodes

def shortlist_first_date_lower(D,Y,n):
    """my reimplementation of the short-list lemma: no start v<=Y reaches D in r<n steps.
    v in [ceil(2^r D/3^a) - r, floor(2^r D/3^a)] ∩ ((2Y-1)/3, Y]  (requires Y>r+1)."""
    assert Y>n+1
    trials=0
    for r in range(1,n):
        for a in range(0,r+1):
            num=(2**r)*D; den=3**a
            hi=min(num//den,Y); lo=max(-(-num//den)-r,(2*Y-1)//3+1)
            for v in range(lo,hi+1):
                trials+=1
                if walk(v,r)[-1]==D: return False,trials,(v,r)
    return True,trials,None

def analyse(x,u,j,s,R,extra,exhaustive):
    a=walk(x,j+1); b=walk(u,s)
    H,Z=a[j],a[j+1]; V=min(a[1:j+1]); Y=V-1; L=72*Y+extra
    out={}
    out['Y,H,Z']=(Y,H,Z); out['H odd']=H%2==1; out['b[-1]==Z']=b[-1]==Z
    out['x,u<=Y']=(x<=Y,u<=Y); out['H/Y']=float(F(H,Y)); out['H<=R*Y']=H<=R*Y
    out['max orig/Y']=float(F(max(a),Y)); out['orig<=6Y throughout']=max(a)<=6*Y
    out['rival peak - 72Y']=max(b)-72*Y; out['peak date']=b.index(max(b)); out['skip (j+1-s)']=j+1-s
    # W229 window: peak within last 68 rival steps
    out['peak within last 68']=max(b[max(0,s-68):])>=L
    # W232 first return
    p=max(i for i in range(s+1) if b[i]>=L); A=b[p]; tau=s-p
    out['A even, L<=A<2L']=(A%2==0, L<=A<2*L); out['tau']=tau
    out['intervening in (2Y,L)']=all(2*Y<b[i]<L for i in range(p+1,s))
    out['>4Y before 3H+1']=all(b[i]>4*Y for i in range(p+1,s-1)); out['b[s-1]==3H+1']=b[s-1]==3*H+1
    fr=next(i for i in range(1,len(b)-p) if b[p+i]<=2*Y); out['first return to <=2Y is Z at tau']=(fr==tau)
    # paired group structure (reverse), d after each completed group
    def groups(path):
        # reverse from the end: group = doublings then one odd predecessor
        gl=[]; i=len(path)-1; cnt=0
        while i>0:
            cnt+=1; i-=1
            if path[i]%2==1: gl.append(cnt); cnt=0
        return gl
    go=groups(a[:j+2]); gr=groups(b)
    ds=[]; S=Sp=0
    for k,l in zip(go,gr):
        S+=k; Sp+=l; ds.append(Sp-S)
    out['d after each paired group (first 40)']=ds[:40]
    Sp=0; before=[]
    for (k,l),dd in zip(zip(go,gr),ds):
        Sp+=l
        if Sp<tau: before.append(dd)
    out['d at groups completed before A (rival depth < tau)']=before
    out['all >=1']=all(dd>=1 for dd in before)
    out['first group with d<0']=next((i+1 for i,d in enumerate(ds) if d<0),None)
    out['rival inverse depth of A']=tau
    # first dates
    if exhaustive:
        out['exhaustive inverse first date H']=inverse_first_date(H,Y,j)
        out['exhaustive inverse first date Z']=inverse_first_date(Z,Y,s)
    out['shortlist H not earlier']=shortlist_first_date_lower(H,Y,j)[:2]
    out['shortlist Z not earlier']=shortlist_first_date_lower(Z,Y,s)[:2]
    out['shortlist Z not earlier than s-1? (sanity: route at s exists)']=shortlist_first_date_lower(Z,Y,s+1)[0]==False
    # lift
    ax=sum(t%2 for t in a[:j]); au=sum(t%2 for t in b[:s])
    dH=2*3**(j+1); dZ=3*dH//2; dx=dH*2**j//3**ax; du=dZ*2**s//3**au
    lifts=[]
    for t in (1,2,7):
        at=walk(x+t*dx,j+1); bt=walk(u+t*du,s)
        Ht,Zt=at[j],at[j+1]; Vt=min(at[1:j+1]); Yt=Vt-1
        rec=dict(t=t,parity_same=[q%2 for q in at[:j+1]]==[q%2 for q in a[:j+1]] and [q%2 for q in bt[:s]]==[q%2 for q in b[:s]],
                 Zt_eq=bt[-1]==Zt, peak_minus_72Yt=max(bt)-72*Yt, orig_le_6Yt=max(at)<=6*Yt,
                 starts_le_Yt=(x+t*dx<=Yt,u+t*du<=Yt), Ht_le_RYt=Ht<=R*Yt, Vt_date_same=at.index(Vt)==a.index(V))
        rec['shortlist Ht']=shortlist_first_date_lower(Ht,Yt,j)[0]; rec['shortlist Zt']=shortlist_first_date_lower(Zt,Yt,s)[0]
        if exhaustive and t<=2:
            rec['exh Ht']=inverse_first_date(Ht,Yt,j)[0]; rec['exh Zt']=inverse_first_date(Zt,Yt,s)[0]
        lifts.append(rec)
    out['lifts']=lifts
    return out

if __name__=='__main__':
  for args in [(45888236199,51624265727,36,34,F(51,50),242,True),
               (223162778500342097070304221330327463,238309080361449299947634439477258879,117,107,F(9,8),188,False)]:
    res=analyse(*args)
    print('==== example',args[2],args[3])
    for k,v in res.items(): print(k,':',v)
