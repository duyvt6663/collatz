# Referee's independent test of W173 (N244): for a shortcut path y_0..y_N with all y_j >= x,
# window length h, corrections e_i = y_{i+h} - 3^{a_i} y_i / 2^h.
#  (1) Core lemma of sections 2-4: any run of consecutive windows in which corrections sharing
#      an odd count differ by at most 1 ("feasible run": exactly what a hit run under SOME
#      constants must satisfy) costs sum x/y_{i+h} <= 90 when h >= 44 (<= 222 when h >= 32).
#      We compute the maximal feasible run starting at every i (two pointers, monotone deques)
#      and report the largest cost seen.
#  (2) The boxed inequality with the BEST constants (fewest misses F):
#      x * sum_{j=h}^N 1/y_j <= 91 (F+1).
# Paths: 3x+1 glides (start until just before first descent), 3x+1 random segments with
# x = segment minimum >= 200, and the same for the 3x-1 mirror; mirror cycles for illustration.
import random, sys
from collections import deque, defaultdict
random.seed(20261214)

def T(y, sgn):  # sgn=+1: 3x+1 shortcut; sgn=-1: 3x-1 shortcut
    return (3*y+sgn)//2 if y & 1 else y//2

def orbit(y, n, sgn):
    out=[y]
    for _ in range(n): out.append(T(out[-1], sgn))
    return out

def glide(x, sgn, cap=5000):
    p=[x]
    while len(p) <= cap:
        z=T(p[-1], sgn)
        if z < x: return p          # y_0..y_{d-1}, all >= x
        p.append(z)
    return None

def corrections(p, h):
    N=len(p)-1
    if N < h: return []
    a=sum(v&1 for v in p[:h]); res=[]
    for i in range(N-h+1):
        if i: a += (p[i+h-1]&1) - (p[i-1]&1)
        res.append((a, (p[i+h]<<h) - 3**a*p[i]))   # numerator of e_i over 2^h
    return res

def max_run_cost(p, h, x):
    C=corrections(p,h); n=len(C)
    if n==0: return 0.0, 0
    one=1<<h
    w=[x/p[i+h] for i in range(n)]
    mx=defaultdict(deque); mn=defaultdict(deque)
    best=0.0; bestlen=0; t=-1; cost=0.0
    for s in range(n):
        if t < s-1: t=s-1; cost=0.0
        while t+1 < n:
            a,E=C[t+1]
            dq1, dq2 = mx[a], mn[a]
            hi = max(E, C[dq1[0]][1]) if dq1 else E
            lo = min(E, C[dq2[0]][1]) if dq2 else E
            if hi-lo > one: break
            t+=1; cost+=w[t]
            while dq1 and C[dq1[-1]][1] <= E: dq1.pop()
            dq1.append(t)
            while dq2 and C[dq2[-1]][1] >= E: dq2.pop()
            dq2.append(t)
        if cost > best: best, bestlen = cost, t-s+1
        # remove s
        if t >= s:
            a=C[s][0]; cost-=w[s]
            if mx[a] and mx[a][0]==s: mx[a].popleft()
            if mn[a] and mn[a][0]==s: mn[a].popleft()
    return best, bestlen

def best_F(p, h):
    C=corrections(p,h); by=defaultdict(list)
    for a,E in C: by[a].append(E)
    one=1<<h; F=0
    for a,v in by.items():
        v.sort(); j=0; cover=0
        for i in range(len(v)):
            while v[i]-v[j] > one: j+=1
            cover=max(cover, i-j+1)
        F += len(v)-cover
    return F

def lhs(p, h, x):
    return sum(x/p[j] for j in range(h, len(p)))

HS=[1,4,8,16,24,31,32,44,64,100,200]
def study(name, paths):
    worst={h:(0.0,0,None) for h in HS}; worstratio={h:(0.0,None) for h in HS}
    for tag,p,x in paths:
        for h in HS:
            if len(p)-1 < h: continue
            c,L=max_run_cost(p,h,x)
            if c > worst[h][0]: worst[h]=(c,L,tag)
            F=best_F(p,h); r=lhs(p,h,x)/(F+1)
            if r > worstratio[h][0]: worstratio[h]=(r,(tag,F))
    print('==',name,'paths',len(paths))
    for h in HS:
        print(f'  h={h:3d} max feasible-run cost {worst[h][0]:9.3f} (run length {worst[h][1]}, {worst[h][2]})   max x*sum/(F+1) {worstratio[h][0]:8.3f} {worstratio[h][1]}')
    return worst, worstratio

def glide_paths(sgn, lo, hi, top, extra=()):
    gl=[]
    for x in range(lo, hi):
        if sgn==1 and x%4!=3: continue
        g=glide(x,sgn,cap=3000)
        if g is not None: gl.append((len(g),x,g))
    gl.sort(reverse=True)
    out=[('glide %d'%x,g,x) for _,x,g in gl[:top]]
    for x in extra:
        g=glide(x,sgn,cap=5000); out.append(('glide %d'%x,g,x))
    return out

def segment_paths(sgn, starts, lengths, per):
    out=[]
    for s in starts:
        o=orbit(s, 3000, sgn)
        for L in lengths:
            for _ in range(per):
                i=random.randrange(0, len(o)-L)
                seg=o[i:i+L+1]; x=min(seg)
                if x>=200: out.append(('seg %d@%d+%d'%(s,i,L),seg,x))
    return out

which = sys.argv[1] if len(sys.argv)>1 else 'all'
if which in ('plus','all'):
    P1 = glide_paths(1, 200, 400000, 25, extra=(2788008987, 6608613895, 4182013481, 7057147751, 63728127, 1200991791))
    study('3x+1 glides (start until first descent)', P1)
    starts=[random.randrange(10**15,10**16)|1 for _ in range(15)] + [2**200-1, 3**120+7, 10**40+1]
    study('3x+1 random segments, x = segment minimum', segment_paths(1, starts, [60,200,600], 6))
if which in ('minus','all'):
    M1 = glide_paths(-1, 200, 400000, 25)
    study('3x-1 glides', M1)
    starts=[random.randrange(10**15,10**16)|1 for _ in range(15)] + [2**200-1, 3**120+7, 10**40+1]
    study('3x-1 random segments, x = segment minimum', segment_paths(-1, starts, [60,200,600], 6))
    # mirror cycles repeated 40 times (x = cycle minimum 5 or 17 is BELOW W173's x >= 200)
    cyc=[('cycle 5 x40', orbit(5, 3*40, -1), 5), ('cycle 17 x40', orbit(17, 11*40, -1), 17)]
    study('3x-1 cycles (outside x>=200)', cyc)
