# Independent checks of N151, part 2: multiplicity lemma, uniqueness via forced odd
# extension (end-to-end brute force on small endpoints), 1^j00 local identity and the
# 4 mod 6 frequency on Bernoulli(q) parity words.  Referee script, 14 Dec 2026.
from math import log, log2, floor
import random
al=log2(3); q=1/al; r=1-q
L2,L3=log(2),log(3)
T=lambda x:(3*x+1)//2 if x&1 else x//2
random.seed(7)

# (a) multiplicity lemma: words of length t, b odds, last step odd, all t_i >= alpha*i,
#     legal at a fixed residue mod 3^b: count <= 1 + (b/3) 2^(t - alpha b)
worst=0
for b in range(1,8):
    for rho in range(1,3**b+1):
        counts={}
        stack=[(rho,0,0)]
        while stack:
            y,l,o=stack.pop()
            if l>=16: continue
            stack.append((2*y,l+1,o))
            if y%3==2 and l+1>=al*(o+1):
                o2=o+1; l2=l+1
                counts[(l2,o2)]=counts.get((l2,o2),0)+1
                if o2<b: stack.append(((2*y-1)//3,l2,o2))
        for (t,o),n in counts.items():
            if o!=b: continue
            bound=1+(b/3)*2**(t-al*b)
            worst=max(worst,n/bound)
            assert n<=bound,(b,rho,t,n,bound)
print('[multiplicity] b<=7, t<=16, all residues: max count/bound = %.3f (<=1 required)'%worst)

# (b) uniqueness via forced odd extension, end to end.
def words_upto(Y,A,Lcap):
    # all reverse words with exactly A odds ending at the A-th odd, length<=Lcap: (length, end state)
    out=[]; stack=[(Y,0,0)]
    while stack:
        y,l,o=stack.pop()
        if o==A: out.append((l,y)); continue
        if l>=Lcap: continue
        stack.append((2*y,l+1,o))
        if y%3==2: stack.append(((2*y-1)//3,l+1,o+1))
    return out
def has_fast(Y,A):
    stack=[(Y,0,0)]
    while stack:
        y,l,o=stack.pop()
        if o>=1 and l<=al*o: return True
        if l>=floor(al*A) or o>=A: continue
        stack.append((2*y,l+1,o))
        if y%3==2: stack.append(((2*y-1)//3,l+1,o+1))
    return False
def best_all(Y,N):
    # all reverse words of length<=N from Y: return list of (logmult, start, length, odds)
    res=[]; stack=[(Y,0,0)]
    while stack:
        y,l,o=stack.pop()
        if l>0: res.append((o*L3-l*L2,y,l,o))
        if l==N: continue
        stack.append((2*y,l+1,o))
        if y%3==2: stack.append(((2*y-1)//3,l+1,o+1))
    return res
stats=dict(tested=0,cond_ok=0,unique_ok=0,cond_fail=0,cond_fail_nonunique=0,spread_ok=0)
for A in range(5,15):
    for trial in range(80):
        Y=random.randrange(1,3**A)
        if Y%3==0 or has_fast(Y,A): continue
        ws=words_upto(Y,A,floor(al*A)+12)
        if not ws: continue
        Lm=min(l for l,_ in ws); Ms=Lm-al*A
        sh=[u for l,u in ws if l==Lm]
        k=1
        while (al-1)*k<=Ms: k+=1
        spread=max(sh)-min(sh)
        assert spread < (A/3)*2**Ms; stats['spread_ok']+=1
        v=sh[0]
        # refine Y so that v == -1 mod 3^k (v moves by 2^Lm per step of 3^A in Y)
        if Lm+k>40: continue
        j=((-1-v)*pow(2**Lm,-1,3**k))%3**k
        Yj=Y+3**A*j
        vj=[u for l,u in words_upto(Yj,A,Lm) if l==Lm]
        # the same word from Yj ends at v + j*2^Lm (affine in Y); locate it
        target=v+j*2**Lm
        assert target in vj and (target+1)%3**k==0
        Yr=Yj; N=Lm+k
        seed=target
        for _ in range(k): seed=(2*seed-1)//3
        res=best_all(Yr,N)
        top=max(x[0] for x in res)
        winners=[x for x in res if abs(x[0]-top)<1e-9]
        stats['tested']+=1
        cond=(A/3)*2**Ms<3**k
        # forward path checks
        xs=[seed]
        for _ in range(N): xs.append(T(xs[-1]))
        assert xs[N]==Yr
        o=0; pm=True
        for i in range(1,N+1):
            o+=xs[i-1]&1
            pm&= 3**o>2**i
        fm=3**o/2**N
        if cond:
            stats['cond_ok']+=1
            if len(winners)==1 and winners[0][1]==seed and winners[0][2]==N and pm and 1<fm<1.5:
                stats['unique_ok']+=1
            else: print('FAIL',A,Y,winners[:3],pm,fm)
        else:
            stats['cond_fail']+=1
            if len(winners)>1: stats['cond_fail_nonunique']+=1
print('[uniqueness end-to-end]',stats)

# (c) 1^j 00 local identity and 4 mod 6 frequency on Bernoulli(q) words
def seed_of(word):
    n=len(word); C=0; m=0
    for i,b in enumerate(word):
        if b: C=3*C+2**i; m+=1
    M=2**n
    return (-C*pow(3**m,-1,M))%M or M
tot46=0; totN=0; ident=0
for rep in range(4):
    N=3000
    w=[1 if random.random()<q else 0 for _ in range(N)]
    w[0]=1
    x=seed_of(w); xs=[x]
    for _ in range(N): xs.append(T(xs[-1]))
    assert [v&1 for v in xs[:N]]==w
    tot46+=sum(1 for v in xs[:N] if v%6==4); totN+=N
    for i in range(N-4):
        # block 1^j 00 with j>=2 ending at i+..: find positions of '1100'
        if w[i:i+4]==[1,1,0,0]:
            u=xs[i+1]; z=(u-2)//3
            assert u%3==2 and z%2==1
            zz=[z]
            for _ in range(3): zz.append(T(zz[-1]))
            assert [v&1 for v in zz[:3]]==[1,0,1] and zz[3]==xs[i+4] and xs[i+3]%6==4
            ident+=1
print('[4 mod 6] frequency %.5f over %d dates (prediction r^2/(1+r)=%.5f); 1100 identity checked %d times'%(tot46/totN,totN,r*r/(1+r),ident))
