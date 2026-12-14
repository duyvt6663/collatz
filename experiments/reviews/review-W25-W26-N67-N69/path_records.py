"""Independent test of N69's exploratory bound R(k,h) <= 2^(k-h) on single orbits.
A label is an odd x of bit length k with (3x+1)/2 odd... (i.e. next odd value > 2^k) whose first k
shortcut values stay above 2^(k-1).  If an orbit has a label at level k and later a label at level
>= 2k+1, then R(k,k+1) >= 1 > 2^(-1) and the bound is false.  Written independently of W26."""
import sys

def T(x): return (3*x+1)>>1 if x&1 else x>>1

def orbit(n):
    p=[n]
    while p[-1]!=1: p.append(T(p[-1]))
    return p

def labels(p):
    out=[]
    for i,v in enumerate(p[:-1]):
        if not v&1 or v==1: continue
        k=v.bit_length(); B=1<<k
        w=3*v+1
        nxt=w>>((w&-w).bit_length()-1)
        if nxt<=B: continue
        seg=p[i+1:i+k+1]
        if len(seg)<k or min(seg)<=B>>1: continue
        out.append((i,k,v))
    return out

# path records of the standard 3n+1 map (start, max of standard orbit), from Roosendaal's table as remembered;
# the max is recomputed below so a wrong memory shows up as a mismatch.
recs=[(27,9232),(255,13120),(447,39364),(639,41524),(703,250504),(1819,1276936),(4255,6810136),
(4591,8153620),(9663,27114424),(20895,50143264),(26623,106358020),(31911,121012864),(60975,593279152),
(77671,1570824736),(113383,2482111348),(138367,2798323360),(159487,17202377752),(270271,24648077896),
(665215,52483285312),(704511,56991483520),(1042431,90239155648),(1212415,139646736808),
(1441407,151629574372),(1875711,155904349696),(1988859,156914378224),(2643183,190459818484),
(2684647,352617812944),(3041127,622717901620),(3873535,858555169576),(4637979,1318802294932),
(5656191,2412493616608),(6416623,4799996945368),(6631675,60342610919632),(19638399,306296925203752),
(38595583,474637698851092),(80049391,2185143829170100),(120080895,3277901576118580),
(210964383,6404797161121264),(319804831,1414236446719942480),(1410123943,7125885122794452160),
(8528817511,18144594937356598024),(77566362559,49601160286750947379700),
(1980976057694848447,64024667322193133530165877294264738020)]

worst=[]
for n,mx in recs:
    p=orbit(n)
    # standard-map max = max over shortcut values v of (3v+1 if v odd else v)
    smax=max((3*v+1 if v&1 else v) for v in p)
    L=labels(p)
    best=None
    lo=10**9
    for i,k,v in L:
        if lo<10**9:
            gap=k-2*lo
            if best is None or gap>best[0]: best=(gap,lo,k)
        lo=min(lo,k)
    # first label level and highest label level
    print(n, n.bit_length(), 'max ok' if smax==mx else f'max MISMATCH {smax}', 'labels',len(L),
          'lowest-then-highest (level, later level, later-2*lowest):', None if best is None else (best[1],best[2],best[0]), flush=True)
    worst.append((best[0] if best else -99,n,best))
worst.sort(reverse=True)
print('largest (later label level) - 2*(earlier label level):', worst[:5])
