# Independent numerical checks of N151's lemmas (referee, 14 Dec 2026).
# Small-parameter brute force; the asymptotic statements themselves are checked by hand.
from math import log, log2, exp, ceil, floor, comb
from fractions import Fraction as Fr
import itertools, random
al=log2(3); q=1/al; r=1-q
H=-q*log(q)-r*log(r); lam=log(2)-H; c=al*lam/2; th=r/(3*q)
print('[constants] alpha=%.6f q=%.6f r=%.6f H=%.6f ln2-H=%.6f c=%.6f theta=%.6f'%(al,q,r,H,lam,c,th))
print('  3^(alpha-1)/2=%.6f  (alpha<8/5: %s)'%(3**(al-1)/2, al<1.6))
print('  r^(1-alpha)/(3q)=%.9f  exp(-alpha(ln2-H))=%.9f'%(r**(1-al)/(3*q), exp(-al*lam)))
print('  theta^q/r=%.9f  exp(-(ln2-H))=%.9f'%(th**q/r, exp(-lam)))
print('  1+ln(r)/2=%.5f  1+2ln(q)=%.5f  r^2/(1+r)=%.6f'%(1+log(r)/2, 1+2*log(q), r*r/(1+r)))
print('  2r<1: %s'%(2*r<1))

def legal(Y,word):
    # reverse word: '0'=inverse doubling, '1'=inverse odd (needs y%3==2)
    y=Y
    for b in word:
        if b=='1':
            if y%3!=2: return None
            y=(2*y-1)//3
        else: y=2*y
    return y

# (1) every reverse word with a odds is legal on exactly one residue mod 3^a
cnt=0
for l in range(1,11):
    for w in itertools.product('01',repeat=l):
        w=''.join(w); a=w.count('1')
        if a==0 or a>6: continue
        good=[R for R in range(1,3**a+1) if legal(R,w) is not None]
        assert len(good)==1; cnt+=1
print('[unique residue] %d reverse words (len<=10, 1..6 odds): each legal on exactly one class mod 3^a'%cnt)

# helper: all reverse gap-words from integer Y with exactly a odds, last step odd, length<=Lmax
def gapwords(Y,a,Lmax):
    res=[]
    stack=[(Y,0,0,())]
    while stack:
        y,l,o,ts=stack.pop()
        if o==a: res.append((l,ts,y)); continue
        if l>=Lmax: continue
        stack.append((2*y,l+1,o,ts))
        if y%3==2: stack.append(((2*y-1)//3,l+1,o+1,ts+(l+1,)))
    return res

# (2) E W identity for D=3..5, with lengths truncated at Lmax (compare to truncated geometric sum)
for Dd in (3,4,5):
    Lmax=Dd+14
    tot=Fr(0)
    for R in range(1,3**Dd+1):
        for l,ts,y in gapwords(R,Dd,Lmax): tot+=Fr(1)  # count words
    # exact count of D-gap words of length<=Lmax is sum_l C(l-1,D-1)
    words=sum(comb(l-1,Dd-1) for l in range(Dd,Lmax+1))
    assert tot==words
    Wavg=sum(sum(r**(l-al*Dd) for l,ts,y in gapwords(R,Dd,Lmax)) for R in range(1,3**Dd+1))/3**Dd
    trunc=sum(comb(l-1,Dd-1)*r**l for l in range(Dd,Lmax+1))*3**(-Dd)*r**(-al*Dd)
    print('[E W] D=%d avg W (len<=%d)=%.8f truncated formula=%.8f  full formula=%.8f'%(Dd,Lmax,Wavg,trunc,(r**(1-al)/(3*q))**Dd))

# (3) fraction of residues mod 3^D with no fast word using 1..D odds; and inside the class of 1 mod 3^b
def has_fast(Y,Dd):
    Lmax=floor(al*Dd)
    stack=[(Y,0,0)]
    while stack:
        y,l,o=stack.pop()
        if o>=1 and l<=al*o: return True
        if l>=Lmax or o>=Dd: continue
        stack.append((2*y,l+1,o))
        if y%3==2: stack.append(((2*y-1)//3,l+1,o+1))
    return False
for Dd in range(2,11):
    M=3**Dd
    nf=[R for R in range(1,M+1) if not has_fast(R,Dd)]
    b=3; inc=[R for R in nf if R%27==1]
    print('[fraction] D=%2d  no-fast fraction=%.4f   within R=1 mod 27: %.4f'%(Dd,len(nf)/M,len(inc)/(M//27) if Dd>=3 else float('nan')))
