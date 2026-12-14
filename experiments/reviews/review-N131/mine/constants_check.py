# Independent recomputation of every constant and count in N131 (Decimal logarithms at 80 digits,
# exact fractions elsewhere). Does not import or copy the author's certify script.
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as F
from math import comb
getcontext().prec=80
B=2075*2**60; N=217976794617; A=137528045312; P=3**65
z3=3*Dc(B)*(Dc(N)*Dc(2).ln()-Dc(A)*Dc(3).ln())
print('3B(N log2 - A log3) =',z3)
Wlow=6449588823
assert z3>Wlow
rho=F(2**102,P); R=1-rho
print('rho',float(rho),'R',float(R))
# phase bound: inverse normalized phases 2^m/3^h, positions 0..64, anchor i
def inv_phase(h):
    # 1/(3^h normalized into [1,2)) computed with integers
    num,den=(3**h,1) if h>=0 else (1,3**(-h))
    while num<den: num*=2
    while num>=2*den: den*=2
    return F(den,num)
sums=[sum(inv_phase(j-i) for j in range(65)) for i in range(65)]
mx=max(sums); i_arg=sums.index(mx)
delta=1-F(65,3*B); G=mx/delta; D=1-F(N,3*B)
print('max phase sum',float(mx),'at anchor',i_arg,'G',float(G))
h=R*G/(65*27*D)
print('h',float(h),'7/512',7/512,'lambda<=h',F(7,512)<=h, F(1,128)<=h)
words=sum(comb(65,k) for k in range(28)); print('words',words)
C1=F(1347472347410049,2**20); C2=F(1146305826124599,2**20)
need=R*Wlow-65-F(A-65,128)-C1
print('first run: marked signed charge >',float(need),' groups >',float(need/G),' floor+1 =',int(need/G)+1)
# also with the sharper per-group cost G-lambda (each group has >=1 marked endpoint): not claimed
J=R*Wlow-C2-h*A-G-64*h
p=G+64*h+R/(3*D); q=R/(9*D); tcoef=G+64*h; m1=R/(3*D)
print('J',float(J),'coeffs: t',float(tcoef),'M1',float(m1),'M2',float(q),' p',float(p))
print('dates with d in {1,2} > J/p =',float(J/p),' spaced > J/(G+64h+RG) =',float(J/(G+64*h+R*G)),' spacing coeff',float(G+64*h+R*G))
print('alternative: 48.3*3e6+0.170*880e6 =',48.3*3e6+0.170*880e6,'< 295e6')
J1=R*Wlow-C1-h*A-G-64*h
print('first-run J (lambda=1/128 table, needs 1/128<=h)',float(J1),' dates >',float(J1/p))
print('L range: 2^37(B-1)/P =',float(F((B-1)*2**37,P)),' 128*2^37 B/P =',float(F(128*B*2**37,P)))
print('128B<2P',128*B<2*P,' 31+66/2^26 <',31+66/2**26)
