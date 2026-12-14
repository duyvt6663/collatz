# own_w69.py - finite checks of the identities used in W69 and two persistence statistics.
import json, math, random
from fractions import Fraction as Fr
from math import comb, log
alpha=math.log(8,9); beta=1-alpha
print('alpha=log_9 8=%.6f beta=log_9(9/8)=%.6f'%(alpha,beta))
print('beta*(1-0.1/alpha)=%.5f  alpha/2=%.4f  alpha/beta=%.3f'%(beta*(1-0.1/alpha),alpha/2,alpha/beta))
lam=Fr(9,8)

def polydiv_8x9(c):
    # divide c (low degree first) by 8X-9 if exact; return quotient or None
    c=[Fr(x) for x in c]; q=[Fr(0)]*(len(c)-1); r=c[:]
    for k in range(len(c)-1,0,-1):
        q[k-1]=r[k]/8; r[k]-=8*q[k-1]; r[k-1]+=9*q[k-1]
    return q if r[0]==0 and all(x.denominator==1 for x in q) else None

def strip(c):
    a=0
    while len(c)>1:
        q=polydiv_8x9(c)
        if q is None: break
        c=[int(x) for x in q]; a+=1
    return c,a

def Sval(S,x): return sum(Fr(s)*x**k for k,s in enumerate(S))

rows=[json.loads(l) for l in open('../verbatim/batch68.jsonl')]
# 1. identities of W69 sections 2-4 on every witness of the 57-letter minimum
n,u,j,e,ans=next(r for r in rows if r[0]==57 and r[2]==0)
R=int(u)+1
v=[R]
for x in e: assert v[-1]%8==x; v.append((9*v[-1]-x)//8)
for (r,c,D),k in zip(ans,(0,1,2)):
    S,a=strip(c); B=sum(map(abs,S)); ds=len(S)-1
    f=[sum(s*e[i+q] for q,s in enumerate(S)) for i in range(n-ds)]
    z=[sum(s*v[i+q] for q,s in enumerate(S)) for i in range(n+1-ds)]
    assert all(8*z[i+1]==9*z[i]-f[i] for i in range(n-ds))
    m_eq=n-r
    assert all(i in D or sum(cc*e[i+q] for q,cc in enumerate(c))==0 for i in range(m_eq))
    # y_i with the letters extended by zeros; |S(E)y_i| <= ||S||_1
    y=[sum(Fr(e[i+q]*8**q,9**(q+1)) for q in range(n-i)) for i in range(n+1)]
    y0=y[0]; Sl=Sval(S,lam); worst=Fr(0)
    for i in range(n+1-ds):
        rest=z[i]-lam**i*Sl*(R-y0)
        assert rest==sum(Fr(s)*y[i+q] for q,s in enumerate(S)); worst=max(worst,abs(rest))
    A=abs(Sl)*(R-y0); t=0
    while lam**t*A<n*B: t+=1
    print('witness k=%d order %d: 8X-9 factors %d, ||S||_1=%d, log9|S(9/8)|=%.3f, max|S(E)y_i|=%.3f <= B, first t with lam^t A>=nB: %d, f nonzero at %s'
          %(k,r,a,B,math.log(abs(float(Sl)),9),float(worst),t,[i for i,x in enumerate(f) if x]))
    # Section 4 telescoping identity from t over m steps, intervals = maximal runs of nonzero f
    m=len(f)-t
    if m>0:
        idx=[i for i in range(m) if f[t+i]]; runs=[]
        for i in idx:
            if runs and runs[-1][1]==i: runs[-1][1]=i+1
            else: runs.append([i,i+1])
        lhs=9**m*z[t]-sum(8**a_*9**(m-b_)*sum(f[t+q]*8**(q-a_)*9**(b_-1-q) for q in range(a_,b_)) for a_,b_ in runs)
        assert lhs==8**m*z[t+m]
        print('   telescoping identity holds over m=%d steps with %d intervals'%(m,len(runs)))

# 2. Section 1 rank claim on the 57-letter word: shifts of the order-25 rule, w=ceil(sqrt n)
r,c,D=ans[2]; w=math.isqrt(n-1)+1; l=r+w
bad=set(i-q for i in D for q in range(w+1))
ret=[e[i:i+l+1] for i in range(n-l) if i not in bad]
def rank(M):
    M=[[Fr(x) for x in row] for row in M]; rk=0
    for col in range(len(M[0])):
        p=next((i for i in range(rk,len(M)) if M[i][col]),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(len(M)):
            if i!=rk and M[i][col]:
                f_=M[i][col]/M[rk][col]; M[i]=[x-f_*y_ for x,y_ in zip(M[i],M[rk])]
        rk+=1
    return rk
print('Section 1: w=%d, l=%d, retained rows %d, rank %d <= r=%d'%(w,l,len(ret),rank(ret),r))

# 3. Section 2 backward divisibility: integer solutions of (8E-9)^a f = 0 on a gap are divisible by 8^(b-i)
rng=random.Random(97); checked=0
for trial in range(300):
    a=rng.randint(1,4); L=rng.randint(1,12)
    # choose the a values after the gap as multiples of 9^(a*L) so that back-substitution stays integral
    tail=[rng.randint(-50,50)*9**(a*L) for _ in range(a)]
    f=[None]*L+tail
    for i in range(L-1,-1,-1):
        s=-sum(comb(a,q)*8**q*(-9)**(a-q)*f[i+q] for q in range(1,a+1))
        assert s%((-9)**a)==0; f[i]=s//(-9)**a
        assert f[i]%8**(L-i)==0; checked+=1
print('Section 2 divisibility: %d gap entries checked'%checked)

# 4. Persistence statistics for the minima M_n (n=24..57)
mins={}
for line in open('../verbatim/minima68.txt'):
    N_,M_,word=line.split(); mins[int(N_)]=(int(M_),word)
fib=[0,1]
while len(fib)<70: fib.append(fib[-1]+fib[-2])
print(' n   log8(M_n)  n-log8(F(n+2))  x_n=log9(M_n+1)/n')
diffs=[]
for N_ in sorted(mins):
    M_=mins[N_][0]; pred=N_-math.log(fib[N_+2],8); diffs.append(math.log(M_,8)-pred)
    if N_%4==0 or N_==57: print('%2d  %8.2f  %8.2f  %.3f'%(N_,math.log(M_,8),pred,math.log(M_+1,9)/N_))
print('mean log8(M_n) - [n - log8 F(n+2)] over n=24..57: %.2f (sd %.2f)'%(sum(diffs)/len(diffs),(sum((d-sum(diffs)/len(diffs))**2 for d in diffs)/len(diffs))**.5))
plateaus=sum(mins[N_][0]==mins[N_+1][0] for N_ in range(24,57))
expected=sum((1 if mins[N_][1][-1]=='A' else 2)/8 for N_ in range(24,57))
print('plateaus M_{n+1}=M_n for n=24..56: %d of 33; uniform-digit expectation %.1f'%(plateaus,expected))

# 5. How close are the selected two-interval witnesses to vanishing at 9/8?
for grp,sel in (('minima',lambda j:j==0),('controls',lambda j:j>0)):
    vals=[]; fac=0
    for N_,u_,j_,e_,ans_ in rows:
        if not sel(j_): continue
        S,a=strip(ans_[2][1]); fac+=a>0
        vals.append(math.log(abs(float(Sval(S,lam))),9)/N_)
    vals.sort()
    print('%s: log9|S(9/8)|/n min %.3f median %.3f; witnesses with an 8X-9 factor %d of %d'%(grp,vals[0],vals[len(vals)//2],fac,len(vals)))
