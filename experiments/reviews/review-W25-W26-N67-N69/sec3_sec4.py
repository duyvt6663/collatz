"""W25 sections 3 and 4: the sparseness bound and the 2^k-1 family (independent code)."""
from math import comb, log2, ceil
b=1/log2(3); t=b/(1-b)
H=-b*log2(b)-(1-b)*log2(1-b)
print('beta=%.6f t=%.6f H2(beta)=%.6f'%(b,t,H))
# exact |P_k| from frontier.c (k=20..28) for comparison
P={20:13682,21:27210,22:49061,23:89328,24:172415,25:306691,26:586482,27:1102575,28:1936556}
first=None
for k in list(range(20,29))+[40,60,80,90,100,120,150]:
    chern=(1+t)**k*t**(-b*(k-2))
    exact=sum(comb(k,u) for u in range(k+1) if 3**u>2**(k-2))
    ports=(2**k)//12
    if first is None and chern<ports: first=k
    print(k,'|P_k|=',P.get(k,'-'),' exact word count=%d (2^%.2f)'%(exact,log2(exact)),' Chernoff=2^%.2f'%log2(chern),' ports~2^k/12=2^%.2f'%log2(ports))
kk=next(k for k in range(2,400) if (1+t)**k*t**(-b*(k-2))<2**k/12)
ke=next(k for k in range(2,400) if sum(comb(k,u) for u in range(k+1) if 3**u>2**(k-2))<2**k/12)
print('first k where the Chernoff bound beats the trivial port count 2^k/12:',kk,'; exact binomial count:',ke)
import math
print('fit |P_k| growth 20->28: 2^(%.3f k)'%((log2(P[28])-log2(P[20]))/8))
# section 4: 2^k-1 family. Count the successive one-level upward edges actually produced, compare floor(k/12).
def T(x): return (3*x+1)>>1 if x&1 else x>>1
def lab(x):
    if x<=1 or not x&1: return False
    k=x.bit_length(); B=1<<k
    w=3*x+1; w>>=(w&-w).bit_length()-1
    if w<=B: return False
    y=x
    for _ in range(k):
        y=T(y)
        if y<=B//2: return False
    return True
worst=None
for k in range(12,301):
    x=2**k-1; levels=[]
    for i in range(k):
        if x&1 and lab(x): levels.append(x.bit_length())
        x=T(x)
    assert x==3**k-1
    # successive labels along the rising prefix
    chain=0
    for a,c in zip(levels,levels[1:]):
        if c==a+1: chain+=1
        else: break
    assert chain>=k//12, (k,chain)
    r=chain/k
    if worst is None or r<worst[0]: worst=(r,k,chain)
print('2^k-1, k=12..300: successive +1 label edges along the rising prefix >= floor(k/12) for all k; min chain/k=%.3f at k=%d (chain %d)'%worst)
