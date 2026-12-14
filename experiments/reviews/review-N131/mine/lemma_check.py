# Independent check of the N131 rounding lemma ("two signed roundings and wrap").
# Part 1 (full scale, n=65, P=3^65, 64-bit grid, K=2^38): for random reversed words with at most 27 ones,
#   compute the exact least residue s of (y-1)/2 mod P, L=K*s/P, and e from the U/V split at a random cut
#   (and at the N131 cut rule); check that L-e reduced mod K lies in (-1, 1+66/2^26).
# Part 2 (scaled replica with genuine hits): n gaps, P=3^n, grid 2^g, projection 2^p, K=2^(g-p),
#   B' chosen with K B'/(2P) just below 32. For EVERY word whose odd endpoint y (from the residue) lies in
#   [B',128B'), check 31<=e<=4096 and that the price is at least the exact charge max(0,c B'/y - lam).
import random, sys
from fractions import Fraction as Fr
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def terms(word,P):
    # word: list of reverse gaps (1 or 2). returns list of 66 residues: constant then 3^j 2^(-1-t_j)
    inv2=pow(2,-1,P); res=[(P-1)//2]; t=0
    for j,g in enumerate(word):
        t+=g; res.append(3**j*pow(inv2,1+t,P)%P)
    return res
def e_of(res,P,g,p,split):
    M=1<<g; grid=[(r<<g)//P for r in res]
    U=sum(grid[:split])%M          # constant + first part
    V=(-sum(grid[split:]))%M       # negated second part
    return ((U>>p)-(V>>p))%(1<<(g-p))
# Part 1
P=3**65; K=1<<38; bad=0; worst_lo=Fr(10); worst_hi=Fr(-10); T=int(sys.argv[2]) if len(sys.argv)>2 else 20000
for it in range(T):
    k=random.randint(0,27); pos=set(random.sample(range(65),k)); word=[1 if i in pos else 2 for i in range(65)]
    res=terms(word,P); s=sum(res)%P; L=Fr(K*s,P)
    # N131 cut rule (cut 46 or 47): left = constant + reverse gaps i with i + ones-before-i < cut
    cut=random.choice([46,47]); ones=0; split=1
    for i in range(65):
        if i+ones<cut: split=i+2
        ones+=word[i]==1
    for sp in (split, random.randint(1,66)):
        e=e_of(res,P,64,26,sp)
        d=(L-e)%K
        if d>K/2: d-=K
        worst_lo=min(worst_lo,d); worst_hi=max(worst_hi,d)
        if not (-1<d<1+Fr(66,2**26)): bad+=1
print('part1 words',T,'violations',bad,'min(L-e)',float(worst_lo),'max(L-e)',float(worst_hi))
# Part 2
Q=1<<20
def price(e,d,base):
    if e<31 or e>4096: return 0
    return max(0,min(Q,((16+8*d)*Q+e-2)//(e-1))-base)
for (n,g,p,s_cap) in [(14,36,18,6),(16,38,18,7),(17,40,20,7),(16,24,10,7),(18,26,11,8)]:
    P=3**n; K=1<<(g-p)
    Bp=(Fr(319,10)*2*P/K).__floor__()
    assert K*Bp<64*P and 31+Fr(n+1,2**p)<Fr(K*(Bp-1),2*P)
    hits=viol=0; minslack=None; tot_exact=Fr(0); tot_price=0
    for bits in range(1<<n):
        k=bin(bits).count('1')
        if k>s_cap: continue
        word=[1 if (bits>>i)&1 else 2 for i in range(n)]
        res=terms(word,P); s=sum(res)%P; y=2*s+1
        if not (Bp<=y<128*Bp): continue
        hits+=1; d=min(2,s_cap-k); c=[Fr(1,2),Fr(3,4),Fr(1)][d]
        for base,lam in ((8192,Fr(1,128)),(14336,Fr(7,512))):
            exact=max(Fr(0),c*Fr(Bp,y)-lam)
            for sp in (random.randint(1,n+1),1,n+1):
                e=e_of(res,P,g,p,sp)
                pr=price(e,d,base)
                if not (31<=e<=4096) or Fr(pr,Q)<exact: viol+=1
                sl=Fr(pr,Q)-exact
                minslack=sl if minslack is None else min(minslack,sl)
            if base==8192: tot_exact+=exact; tot_price+=pr
    print(f'part2 n={n} K=2^{g-p} B={Bp} hits={hits} violations={viol} min slack={float(minslack):.3e} sum exact={float(tot_exact):.2f} sum price={tot_price/Q:.2f}')
