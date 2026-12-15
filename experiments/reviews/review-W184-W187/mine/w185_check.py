"""Independent checks for W185 (referee)."""
from fractions import Fraction as F
from itertools import product
import random
a=F(8,9); r=F(9,8)
def arcwidth(pts):
    p=sorted(x%1 for x in pts)
    gaps=[p[i+1]-p[i] for i in range(len(p)-1)]+[p[0]+1-p[-1]]
    return 1-max(gaps)
def union_width(intervals):
    # intervals [lo, lo+len] mod 1 with len<1 ; width of minimal arc covering their union
    iv=sorted(((lo%1),l) for lo,l in intervals)
    # unroll on [0,2): merge and find largest uncovered gap
    pts=[]
    for lo,l in iv: pts.append((lo,lo+l))
    pts+= [(lo+1,hi+1) for lo,hi in pts]
    pts.sort()
    merged=[list(pts[0])]
    for lo,hi in pts[1:]:
        if lo<=merged[-1][1]: merged[-1][1]=max(merged[-1][1],hi)
        else: merged.append([lo,hi])
    gap=F(0)
    for (l1,h1),(l2,h2) in zip(merged,merged[1:]):
        if l1<1: gap=max(gap,l2-h1)
    if len(merged)==1 or merged[0][1]-merged[0][0]>=1: return F(1) if gap==0 else 1-gap
    return 1-gap
def formal_width(s,k,L):
    """exact width of the formal phase set of s=h/8^k, using all words of length L>=k and the
    fact that formal tails fill [0,1]."""
    D=8**L
    ivs=[]
    for w in product((0,1),repeat=L):
        z=(-sum(b*8**i*pow(9,-1-i,D) for i,b in enumerate(w)))%D
        E=sum(b*a**i for i,b in enumerate(w))/9
        lo=s*(z+E); ln=s*a**L   # tail adds s*a^L*[0,1]
        ivs.append((lo,ln) if s>0 else (lo+ln,-ln))
    return union_width(ivs)
opt8=set(); opt64=set()
for j in range(0,8):
    for sg in (1,-1): opt8.add(sg*r**j/8); opt64.add(sg*r**j/64)
res={'2/9':[], '20/81':[], 'other_min':F(1)}
cases=0
for k in range(0,3):
    for h in range(-2*8**k, 2*8**k+1):
        if h==0: continue
        s=F(h,8**k)
        if s.denominator!=8**k and k>0 and s.denominator<8**k: continue  # count each s once
        wdt=formal_width(s,k,k+5)
        cases+=1
        if s in opt8: assert wdt==F(2,9),(s,wdt); res['2/9'].append(s)
        elif s in opt64: assert wdt==F(20,81),(s,wdt); res['20/81'].append(s)
        else:
            assert wdt>F(20,81),(s,wdt); res['other_min']=min(res['other_min'],wdt)
print("dyadic scales checked:",cases)
print("  width 2/9 exactly at:",sorted(res['2/9']))
print("  width 20/81 exactly at:",sorted(res['20/81']))
print("  smallest width among all other dyadic s:",res['other_min'],float(res['other_min']))

# t=1/64 residue formula: (Z_i+e_i)/64 = b_i/9 - 10 b_{i+1}/81 + e_{i+2}/81 mod 1
for b0,b1 in product((0,1),repeat=2):
    for e2 in (F(0),F(1,3),F(1)):
        for z in range(1,4000):
            if z%8!=(7 if b0 else 0): continue
            z1=(9*z+b0)//8
            if z1%8!=(7 if b1 else 0): continue
            e1=(b1+8*e2)/9; e0=(b0+8*e1)/9
            assert ((z+e0)/64 - (F(b0,9)-F(10*b1,81)+e2/81))%1==0
print("t=1/64 residue formula verified")

# ---- forcing words for a mixed menu, tested on every residue class of the lift ----
def phases(word, z0, eN, t):
    """phases t*(Z_i+e_i) mod 1 for i<N; t*Z_i exact, tail part as float"""
    N=len(word); e=[0.0]*(N+1); e[N]=eN
    for i in range(N-1,-1,-1): e[i]=(word[i]+8*e[i+1])/9
    out=[]; z=z0
    for i,b in enumerate(word):
        tz=(t*z)%1
        out.append((float(tz)+float(t)*e[i])%1.0)
        assert (9*z+b)%8==0; z=(9*z+b)//8
    return out
def fwidth(pts):
    p=sorted(pts); g=max([p[i+1]-p[i] for i in range(len(p)-1)]+[p[0]+1-p[-1]]); return 1-g
def starts_mod(word):
    D=8**len(word); return (-sum(b*8**i*pow(9,-1-i,D) for i,b in enumerate(word)))%D or D
# dyadic forcing: concatenation of all words of length Lw (each word realises its formal interval)
Lw=7
dy=[b for w in product((0,1),repeat=Lw) for b in w]
# steering for non-dyadic s=h/m (k=0): order p of r mod m; block of length p*(m-1)
def steer_block(cur, target, m):
    u=pow(8,-1,m); rm=9*u%m; p=1
    while pow(rm,p,m)!=1: p+=1
    need=((target-cur)*8)%m     # number of ones placed at positions with remaining steps = 0 mod p
    blk=[]
    for j in range(p*(m-1)):
        blk.append(1 if (j%p==p-1 and j//p<need) else 0)
    return blk
def advance(res, bits, m):
    u=pow(8,-1,m)
    for b in bits: res=(9*res+b)*u%m
    return res
def nondyadic_word(h,m,prefix,L=40):
    word=list(prefix)
    for rho in range(m):              # candidate residue of Z_0 mod m
        cur=advance(rho,word,m)
        blk=steer_block(cur,0,m); word+=blk+[0]*L
        cur=advance(rho,word,m)
        tgt=(pow(h,-1,m)*((m-1)//2))%m
        blk=steer_block(cur,tgt,m); word+=blk+[0]*L
    return word
menu=[F(1,8),F(1,64),F(3,64),F(1,5),F(2,7)]
word=list(dy)
for t in menu:
    if t.denominator%5==0 or t.denominator%7==0:
        word=nondyadic_word(t.numerator,t.denominator,word)
word+=list(dy)
N=len(word); z0=starts_mod(word)
D=lambda t: F(2,9) if t in (F(1,8),) else (F(20,81) if t in (F(1,64),) else None)
mins={}
for lift in range(0,35):              # covers every residue mod 5 and mod 7
    z=z0+lift*8**N
    for eN in (0.0,0.5,1.0):
        for t in menu:
            wdt=fwidth(phases(word,z,eN,t))
            mins[t]=min(mins.get(t,9),wdt)
print("forcing word length",N)
for t in menu: print("  t =",t," min observed width over 35 lifts x 3 tails =",round(mins[t],5))
assert mins[F(1,8)]>2/9-0.02 and mins[F(1,64)]>20/81-0.02
assert mins[F(1,5)]>0.4-0.02 and mins[F(2,7)]>3/7-0.02

# ---- quantifier: restricted words beat 2/9 at t=1/8 ----
alt=[1,0]*60
print("alternating word, t=1/8, interior width:",round(fwidth(phases(alt,starts_mod(alt),0.5,F(1,8))[:80]),5)," 2/17 =",round(2/17,5))
random.seed(2); worst=0
for trial in range(300):
    w=[]
    while len(w)<240:
        w+= [0]*random.randint(1,6)+[1]
    w=w[:240]
    if any(x and y for x,y in zip(w,w[1:])): continue
    worst=max(worst,fwidth(phases(w,starts_mod(w),0.5,F(1,8))[:180]))
print("no-11 words, t=1/8, max interior width over 300 random words:",round(worst,5)," bound 26/153 =",round(26/153,5)," 2/9 =",round(2/9,5))
