# Heuristic expectation of the N131 table sums if the residues (y-1)/2 mod 3^65 of the
# 3.96e18 unmarked words were uniformly distributed. Not a proof; a plausibility check of C.
from math import comb, log
from fractions import Fraction as F
K=2**38; Q=2**20; P=3**65; B=2075<<60
def price(e,d,base):
    return max(0,min(Q,((16+8*d)*Q+e-2)//(e-1))-base)
for base,claim in ((4*(Q//512),1347472347410049),(7*(Q//512),1146305826124599)):
    tot=0
    for k in range(28):
        d=min(2,27-k)
        s=sum(price(e,d,base) for e in range(31,4097))
        tot+=comb(65,k)*s
    exp=tot/K
    # exact-weight version: expected sum of max(0,c*B/y-lam) over words with y uniform odd
    lam=base/Q
    ex=0
    for k in range(28):
        c=[0.5,0.75,1][min(2,27-k)]
        if c<=lam: continue
        # integral over y from B to cB/lam of (cB/y-lam) dy, density of odd y per residue class: 1/(2P) per unit y
        ex+=comb(65,k)*B*(c*log(c/lam)-c+lam)/(2*P)
    print('lambda',lam,'grid-price expectation (units)',f'{exp:.6e}','claimed',claim,'ratio claimed/expected',claim/exp,'  exact-weight expectation (charge)',f'{ex:.6e}','claimed/2^20',claim/Q)
print('2^37 B/P =',float(F(B*2**37,P)),' 128*that =',float(F(128*B*2**37,P)))
print('words',sum(comb(65,k) for k in range(28)))
