# Independent exact checks of W183 (N260): forward table, lower shift 11/3, solver-2 threshold,
# bounded 011 runs, 73/17 restricted bound, and the 3n-1 mirror. Exact rational arithmetic throughout.
from fractions import Fraction as F
from itertools import product
import random
random.seed(183)

def least_start(bits):
    n=len(bits); D=8**n; inv9=pow(9,-1,D); s=0
    for i,b in enumerate(bits): s+=b*pow(8,i)*pow(inv9,i+1,D)
    z=(-s)%D
    return z if z else D

def zpath(z,bits):
    Zs=[z]
    for b in bits:
        assert (9*Zs[-1]+b)%8==0
        Zs.append((9*Zs[-1]+b)//8)
    return Zs

def orbit(y,steps,sign=1):
    ys=[y]; par=[]
    for _ in range(steps):
        p=y%2; par.append(p); y=(3*y+sign)//2 if p else y//2; ys.append(y)
    return ys,par

def tails(bits,en):
    e=[None]*(len(bits)+1); e[-1]=en
    for i in range(len(bits)-1,-1,-1): e[i]=(bits[i]+8*e[i+1])/F(9)
    return e

TRIP={1:[0,1,1],0:[1,0,1]}
r=F(9,8)

# --- 0. cross-check the generator against W182's minima M_10 and M_20 ---
def M(n):
    return min(least_start(list(w)) for w in product((0,1),repeat=n))
m10=M(10); print('M_10',m10,'W182 says 2295687',m10==2295687)
m16=M(16); print('M_16',m16)

# --- 1. mod-3 claim exhaustively on residues: outputs of 011 and 101 are 2 mod 3 ---
ok=all(((9*Y+10)//8)%3==2 for Y in range(6,6+8*3*50,8)) and all(((9*Y+7)//8)%3==2 for Y in range(1,1+8*3*50,8))
print('mod3 outputs == 2 for all Y = 6 (011) / 1 (101) mod 8 over 150 residues each:',ok)

# --- 2. forward table + exact band with shift 5, on many finite survivors ---
words=[]
for n in (8,16,24,32,40):
    for _ in range(60): words.append([random.randint(0,1) for _ in range(n)])
# special shapes: long runs of ones, long runs of zeros, alternating
for n in (24,40):
    words+= [[1]*n,[0]+[1]*(n-1),[1,0]*(n//2),[0]*(n-1)+[1],[1]*(n//2)+[0]*(n//2)]
stats=dict(paths=0,dates=0,table=0,band=0,minlo=10.0,maxhi=0.0,lowdef=0,lowdef_gt_113=0,deficit_identity=0,solver_identity=0,Sk_le_floor=0)
for bits in words:
    for en in (F(1,2),F(1,1000),F(999,1000)):
        z=least_start(bits); Zs=zpath(z,bits); n=len(bits)
        e=tails(bits,en); L=[Zs[i]+e[i] for i in range(n+1)]
        assert all(L[i+1]==r*L[i] for i in range(n))
        ys,par=orbit(3*z-7,3*n)
        assert par==sum((TRIP[b] for b in bits),[])
        stats['paths']+=1
        A3=3*L[0]**3   # A^3 with A=3L_0/(2 rho)
        for j in range(3*n+1):
            i,ph=divmod(j,3)
            # table
            if ph==0: assert ys[j]+5==3*Zs[i]-2
            elif ph==1:
                assert 2*(ys[j]+5)==(3*(Zs[i]+1) if bits[i] else 9*Zs[i]-10)
            else: assert ys[j]+5==2*Zs[i+1]
            stats['table']+=1
            B3=A3*r**j; v3=F(ys[j]+5)**3
            assert B3<=v3<=27*B3; stats['band']+=1; stats['dates']+=1
            q=float(v3/B3)**(1/3); stats['minlo']=min(stats['minlo'],q); stats['maxhi']=max(stats['maxhi'],q)
            if ph==1 and i<n and bits[i]==1:
                Bj=3*L[i]/2; assert Bj**3==A3*r**j
                d=Bj-ys[j]; assert d==(7+3*e[i])/2; stats['lowdef']+=1
                if d>F(11,3): stats['lowdef_gt_113']+=1
                # exact deficit expansion to the last triple boundary date 3n+1? use K=3(n-1-i) so j+K is a date 3i'+1
                lows=[k for k in range(i+1,n) if bits[k]==1]
                if not lows: continue
                iK=lows[-1]; K=3*(iK-i); fut=par[j:j+K]
                S=0; f=F(0); a=[F(1)]
                for t,x in enumerate(fut):
                    if x: f+=F(2**t,3**(S+1))
                    S+=x; a.append(F(2**(t+1),3**S))
                jK=j+K
                rem=F(2**K,3**S)*(3*L[iK]/2-ys[jK])
                assert F(2**K*9**(K//3),3**S*8**(K//3))==1   # rho^K * 2^K / 3^S(K) == 1 exactly
                assert d==f+rem; stats['deficit_identity']+=1
                # solver-2's form: f_K = 1/2 + (1/4) sum_{k=1}^{K-1} a_k - a_K/4
                if K>0:
                    assert f==F(1,2)+sum(a[1:K],F(0))/4-a[K]/4; stats['solver_identity']+=1
                # S(k) <= floor(1+2k/3) along the future
                S=0; okS=True
                for k,x in enumerate(par[j:],1):
                    S+=x
                    if 3*S>3+2*k: okS=False
                stats['Sk_le_floor']+=okS
print('forward/band stats',stats)

# --- 3. the 11/3 constant: 1/2 + (1/4) sum 2^k/3^floor(1+2k/3) ---
for Mtr in (1,5,30):
    K=3*Mtr
    s=sum(F(2**k,3**((3+2*k)//3)) for k in range(1,K+1))
    assert s==F(38,3)*(1-F(8,9)**Mtr)
print('partial sums equal (38/3)(1-(8/9)^M); limit 1/2+38/12 =',F(1,2)+F(38,12))
print('W183 (7+3*(1/9))/2 =',(7+F(3,9))/2)

# --- 4. bounded 011 runs: 8^h | Z_i+1  <=>  b_i..b_{i+h-1} all 1; e bounds at runs ---
cnt=0
for bits in words[:200]:
    z=least_start(bits); Zs=zpath(z,bits); n=len(bits); e=tails(bits,F(1,2))
    for i in range(n):
        for h in range(1,n-i+1):
            assert (((Zs[i]+1)%8**h)==0)==all(bits[i:i+h]); cnt+=1
        if bits[i] and (i==0 or not bits[i-1]):
            h=0
            while i+h<n and bits[i+h]: h+=1
            assert e[i]>=1-F(8,9)**h
        if bits[i] and 0 in bits[i:]:
            j0=bits[i:].index(0); assert e[i]<=1-F(8,9)**j0/9
print('8^h | Z+1 <=> h ones: checked',cnt,'(i,h) pairs')
# converse direction exhaustively: every Z<8^5 with 8^h|Z+1 is forced to b=1 h times
for Zc in range(7,8**5,8):
    h=0; w=Zc+1
    while w%8==0: w//=8; h+=1
    x=Zc
    for _ in range(h):
        assert x%8==7; x=(9*x+1)//8
print('forced ones from 8^h | Z+1: all Z=7 mod 8 below 8^5 ok')

# --- 5. W57 restriction (no 00): min tail at a one -> 9/17, shift > 73/17 ---
best={}
for n in range(2,19):
    m=min(sum(F(8,9)**j for j,b in enumerate(w) if b)/9 for w in product((0,1),repeat=n) if w[0]==1 and '00' not in ''.join(map(str,w)))
    best[n]=m
alt=lambda n: sum(F(8,9)**j for j in range(0,n,2))/9
print('min over no-00 words of truncated e (tail>=0) equals alternating 1010..:',all(best[n]==alt(n) for n in best), float(best[18]),'-> 9/17 =',9/17)
# Bellman check: with the infimum tails m1=9/17 (after a forced one) and m0=8/17 (free next bit),
# the minimum of truncated sum + (8/9)^n * tail over no-00 words starting with 1 is exactly 9/17 for every n.
m1,m0=F(9,17),F(8,17)
bell=all(min(sum(F(8,9)**j for j,b in enumerate(w) if b)/9+F(8,9)**n*(m1 if w[-1]==0 else m0)
             for w in product((0,1),repeat=n) if w[0]==1 and '00' not in ''.join(map(str,w)))==m1 for n in range(1,17))
print('Bellman fixed point: inf e at a one under no-00 = 9/17 for n=1..16:',bell)
print('(7+3*9/17)/2 =',(7+F(27,17))/2)
# real W57-type survivors (no 00) need shift > 73/17 at every one
worst=F(100)
for _ in range(200):
    n=30; w=[1]
    while len(w)<n: w.append(1 if w[-1]==0 else random.randint(0,1))
    z=least_start(w); Zs=zpath(z,w); e=tails(w,F(9,17) if w[-1]==0 else F(8,17))
    ys,par=orbit(3*z-7,3*n)
    for i,b in enumerate(w):
        if b:
            L=Zs[i]+e[i]; assert 3*L/2-ys[3*i+1]==(7+3*e[i])/2
            worst=min(worst,(7+3*e[i])/2)
print('W57-type survivors (200 random no-00 words, n=30, infimum tails): smallest needed shift at a one:',float(worst),'>= 73/17 =',73/17,worst>=F(73,17))

# --- 6. 3n-1 mirror: Z_m=Z+1 with complemented bits; Y_m=3Z+10 ---
mstats=dict(paths=0,lower_exact=0,upper_excess_min=None,upper_excess_max=None,low_margin_min=None)
for bits in words[:250]:
    z=least_start(bits); n=len(bits); Zs=zpath(z,bits); e=tails(bits,F(1,2)); L=[Zs[i]+e[i] for i in range(n+1)]
    ys,par=orbit(3*z+10,3*n,sign=-1)
    assert par==sum((TRIP[1-b] for b in bits),[])
    # Z_m recurrence 8Z'=9Z-b_m with Z_m=Z+1, b_m=1-b
    for i in range(n): assert 8*(Zs[i+1]+1)==9*(Zs[i]+1)-(1-bits[i])
    mstats['paths']+=1
    A3=3*L[0]**3
    for j in range(1,3*n+1):
        assert F(ys[j])**3>=A3*r**j   # exact lower edge holds with NO shift
    for i in range(n):
        j=3*i+1; Bj=3*L[i]/2
        if bits[i]==0:  # mirror low choice (mirror word 011)
            d=ys[j]-Bj; assert d==5-F(3,2)*e[i]
            mstats['low_margin_min']=d if mstats['low_margin_min'] is None else min(mstats['low_margin_min'],d)
        else:           # mirror high choice (mirror word 101)
            x=ys[j]-3*Bj; assert x==F(29,2)-F(9,2)*e[i]
            mstats['upper_excess_min']=x if mstats['upper_excess_min'] is None else min(mstats['upper_excess_min'],x)
            mstats['upper_excess_max']=x if mstats['upper_excess_max'] is None else max(mstats['upper_excess_max'],x)
mstats={k:(float(v) if isinstance(v,F) else v) for k,v in mstats.items()}
print('mirror stats',mstats)
ys,par=orbit(10,6,sign=-1); print('mirror Z_m=1 (Y=10):',ys,par,'= cycle {5,7,10}; 3n+1 analogue Z=0, Y=-7:',orbit(-7,6)[0])
