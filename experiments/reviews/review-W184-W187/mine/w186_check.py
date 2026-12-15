"""Independent checks for W186 (referee): the hypothesis tested directly as a lattice distance."""
from fractions import Fraction as F
from itertools import product
from math import gcd
import random
r=F(9,8)
def least(word):
    D=8**len(word)
    return (-sum(b*8**i*pow(9,-1-i,D) for i,b in enumerate(word)))%D
def mu(B,C,a,d):
    """min over all integer lifts Z0 of B and W0 of C of |W0 - (a/d) Z0| / 8^n  (n=len(C))"""
    n=len(C); nk=len(B)
    z=least(B); w=least(C)
    g=gcd(d*8**n, a*8**nk)
    x0=(d*w-a*z)%g
    return F(min(x0,g-x0), d*8**n)
def legal(word,H): return '1'*(H+1) not in ''.join(map(str,word))
def outputs(B,f,k,n): return [f[tuple(B[i:i+k+1])] for i in range(n)]
alphas=sorted({F(a,d) for d in range(1,13) for a in range(1,3*d+1)})
n=26
summary=[]
for H in (1,2):
    for k in (0,1,2):
        windows=[w for w in product((0,1),repeat=k+1) if legal(w,H)]
        pats=[p for L in (1,2,3) for p in product((0,1),repeat=L) if legal(p,H) and p[0]==1 and p[-1]==1]
        tests=[]
        for p in pats:
            Lpad=(n-len(p))//2
            B=[0]*Lpad+list(p)+[0]*(n+k-Lpad-len(p))
            if legal(B,H): tests.append(B)
        passing=[]
        for vals in product((0,1),repeat=len(windows)):
            f=dict(zip(windows,vals))
            for al in alphas:
                worst=max(mu(B,outputs(B,f,k,n),al.numerator,al.denominator) for B in tests)
                if worst<F(1,8**12):     # far below any fixed constant: passes the o(8^n) test at this n
                    passing.append((vals,al))
        expected=[]
        for j in range(k+1):
            expected.append((tuple(w[j] for w in windows), r**j))
        if H==1:
            for j in range(k):
                expected.append((tuple(w[j]+w[j+1] for w in windows), r**j+r**(j+1)))
        exp_in_grid=[(v,al) for v,al in expected if al in alphas]
        ok=set(passing)==set(exp_in_grid)
        summary.append((H,k,len(windows),2**len(windows)*len(alphas),len(passing),ok))
        print(f"H={H} k={k}: {2**len(windows)} codes x {len(alphas)} scales; passing pairs {passing}; matches W186 list (within grid): {ok}")
        assert ok
# the listed operations are exact on random legal words
random.seed(3)
for trial in range(500):
    H=random.choice((1,2)); n=random.randint(5,40)
    B=[]
    while len(B)<n+3:
        B.append(random.randint(0,1))
        if not legal(B,H): B[-1]=0
    D=8**len(B); Z=[least(B) or D]
    for b in B: Z.append((9*Z[-1]+b)//8)
    for j in range(2):
        W=[Z[i+j] for i in range(n+1)]
        for i in range(n): assert 8*W[i+1]==9*W[i]+B[i+j]
        if H==1:
            W=[Z[i+j]+Z[i+j+1] for i in range(n+1)]
            for i in range(n): assert 8*W[i+1]==9*W[i]+B[i+j]+B[i+j+1]
print("shift and adjacent-sum codes verified exactly on 500 random legal words")
# quantifier: on the alternating sublanguage the rule c_i = 1 - b_i contracts by 8/9
for n in (10,20,30,40):
    B=[(i+1)%2 for i in range(n)]     # 1010...
    C=[1-b for b in B[:n]]
    print(f"alternating n={n}: min |W0 - (8/9) Z0| = {mu(B,C,8,9)*8**n}  (W0=Z_(-1) gives at most 1/9)")
    assert mu(B,C,8,9)*8**n <= F(1,9)

# ---- the other phase of the alternating sublanguage ----
for n in (11,25):
    B=[i%2 for i in range(n)]       # 0101...
    C=[1-b for b in B]
    assert mu(B,C,8,9)*8**n <= F(1,9)
print("alternating 0101... also passes with scale 8/9")
# ---- F_+ interval lemma, random periodic words (float, 1e-12 slack) ----
a_=8/9
def Fplus(delta,K=3000): return (1-a_)**2*sum(a_**(k-1)*(1+int(k*delta+1e-12)) for k in range(1,K))
def maxtail(w):
    n=len(w); best=0
    for i in range(n):
        s=0.0; 
        for j in range(n): s+=w[(i+j)%n]*a_**j
        best=max(best,(1-a_)*s/(1-a_**n))
    return best
random.seed(5); tested=0
for delta in (0.2,1/3,0.5,2/3):
    Fp=Fplus(delta)
    for trial in range(400):
        n=random.randint(10,40)
        # perturbed mechanical word of density about delta
        w=[int((i+1)*delta+1e-12)-int(i*delta+1e-12) for i in range(n)]
        for _ in range(random.randint(0,3)):
            w[random.randrange(n)]=random.randint(0,1)
        if maxtail(w)>Fp+1e-12: continue
        tested+=1
        for i in range(n):
            m=0
            for L in range(1,3*n):
                m+=w[(i+L-1)%n]
                assert m < L*delta+1+9*delta+1e-9,(w,delta)
print("F_+ interval lemma: periodic words with max tail <= F_+(delta) tested:",tested)
