# Controls for N259 on real integer paths at rho=(9/8)^(1/3), theta=log3(2 rho)=2/3.
# (a) eq. (4): D = 2^l y_j - 3^u y_i is >= 0 and D << (2 rho)^l for every subpath [i,j] of a path above A rho^j.
# (b) 3n+1 triple survivors (exact lower edge fails by (7+3e)/2 at 011 dates): with A'=(1-eps)A the lower trend
#     holds and the marked dates y_j > (3+C/(1+j))B'_j are exactly the 101 middle dates.
# (c) 3n-1 mirror survivors: exact lower edge holds and no date is marked after a few steps (excess is additive).
from fractions import Fraction as F
from math import log2, log
import random
random.seed(259)
r=F(9,8); g=log2(9/8)/3; rho=(9/8)**(1/3)
def least_start(bits):
    n=len(bits); D=8**n; inv9=pow(9,-1,D); s=0
    for i,b in enumerate(bits): s+=b*pow(8,i)*pow(inv9,i+1,D)
    z=(-s)%D; return z if z else D
def tails(bits,en):
    e=[None]*(len(bits)+1); e[-1]=en
    for i in range(len(bits)-1,-1,-1): e[i]=(bits[i]+8*e[i+1])/F(9)
    return e
def orbit(y,steps,sign=1):
    ys=[y]; par=[]
    for _ in range(steps):
        p=y&1; par.append(p); y=(3*y+sign)//2 if p else y//2; ys.append(y)
    return ys,par
def lg(v): # log2 of positive Fraction/int
    v=F(v); return log2(v.numerator)-log2(v.denominator) if v.numerator<2**1000 else (v.numerator.bit_length()-v.denominator.bit_length())
def lift(w,sign):   # N257/W179 parity lifting: least start in [2^N,2^{N+1}) with prescribed parities
    x=y=1<<len(w); u=1
    for j,b in enumerate(w):
        if y%2!=b: x+=1<<j; y+=u
        y=(3**b*y+sign*b)//2; u*=3**b
    return x
out=dict(paths=0,pairs=0,neg=0,maxK=0.0,maxK_mirror=0.0,pos_mirror=0)
for trial in range(60):
    n=random.choice((10,16,24))
    bits=[random.randint(0,1) for _ in range(n)]
    w=[1,1]+sum(([b,1-b,1] for b in bits),[])
    for sign in (1,-1):
        x=lift(w,sign); ys,par=orbit(x,len(w),sign)
        assert par==w
        # lower trend B_j = x rho^j (W179 claim for sign=+1); for the mirror use B_j=(x/2) rho^j as a safe lower trend
        B0=x if sign==1 else F(x,2)
        assert all(F(ys[j])**3>=B0**3*r**j for j in range(len(ys)))
        out['paths']+=1
        S=[0]
        for p in par: S.append(S[-1]+p)
        for i in range(len(ys)):
            for j in range(i+1,len(ys)):
                l=j-i; u=S[j]-S[i]
                D=2**l*ys[j]-3**u*ys[i]; out['pairs']+=1
                if sign==1:
                    if D<0: out['neg']+=1
                    if D>0: out['maxK']=max(out['maxK'],lg(D)-l*(1+g))
                else:
                    if D>0: out['pos_mirror']+=1
                    if D<0: out['maxK_mirror']=max(out['maxK_mirror'],lg(-D)-l*(1+g))
print('(a) eq.(4) on W179-lifted paths and their 3x-1 counterparts:',out)
print('    predicted cap: D/(2rho)^l <= (y_j/B_j)/(3(1-1/rho)) <= (1+9/x)/(1-1/rho); log2 of 1/(1-1/rho) =',log2(1/(1-1/rho)))

# (b) and (c)
res=dict(b_paths=0,b_lower_ok=0,b_marked_equals_101=0,c_paths=0,c_lower_ok=0,c_last_marked=[])
eps=F(1,100); C=1
for trial in range(40):
    n=40; bits=[random.randint(0,1) for _ in range(n)]
    z=least_start(bits); e=tails(bits,F(1,2))
    Z=[z]
    for b in bits: Z.append((9*Z[-1]+b)//8)
    L0=Z[0]+e[0]; A3=3*L0**3   # A^3 for the forward scale B_{3i+1}=3L_i/2
    # 3n+1 path from 3Z-7 with B' = (1-eps) B
    ys,par=orbit(3*z-7,3*n); res['b_paths']+=1
    j0=40
    lower=all(F(ys[j])**3>=(1-eps)**3*A3*r**j for j in range(j0,3*n+1))
    res['b_lower_ok']+=lower
    marked={j for j in range(j0,3*n+1) if F(ys[j])**3>(3+F(C,1+j))**3*(1-eps)**3*A3*r**j}
    pred={3*i+1 for i in range(n) if bits[i]==0 and 3*i+1>=j0}
    res['b_marked_equals_101']+=(marked==pred)
    # mirror path from 3Z+10, same scale (L-hat = L)
    ym,pm=orbit(3*z+10,3*n,sign=-1); res['c_paths']+=1
    res['c_lower_ok']+=all(F(ym[j])**3>=A3*r**j for j in range(1,3*n+1))
    mk=[j for j in range(1,3*n+1) if F(ym[j])**3>(3+F(C,1+j))**3*A3*r**j]
    res['c_last_marked'].append(max(mk) if mk else -1)
res['c_last_marked']=max(res['c_last_marked'])
print('(b),(c):',res)
# also show the first path's marked set vs prediction for transparency
bits=[random.randint(0,1) for _ in range(40)]; z=least_start(bits); e=tails(bits,F(1,2))
L0=z+e[0]; A3=3*L0**3; ys,par=orbit(3*z-7,120)
mk=[j for j in range(0,121) if F(ys[j])**3>(3+F(1,1+j))**3*(1-eps)**3*A3*r**j]
print('example: marked dates',mk)
print('         101 middle dates',[3*i+1 for i in range(40) if bits[i]==0])
