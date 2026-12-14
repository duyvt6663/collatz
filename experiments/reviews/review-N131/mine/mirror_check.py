# Sign-blindness test for N131. Mirror map: odd x -> (3x-1)/2, even x -> x/2.
from fractions import Fraction as F
from decimal import Decimal as Dc, getcontext
getcontext().prec=60
def Tm(x): return (3*x-1)//2 if x&1 else x//2
def Tp(x): return (3*x+1)//2 if x&1 else x//2
# (a) Immediate gain is sign-blind: after an odd input u followed by two halvings, the output z has an odd
#     predecessor under both rules ((2z-1)/3 for 3n+1, (2z+1)/3 for 3n-1).
okp=okm=0
for u in range(1,200001,2):
    a=3*u+1
    if a%8==0: z=a//8; assert (2*z-1)%3==0 and Tp((2*z-1)//3)==z; okp+=1
    b=3*u-1
    if b%8==0: z=b//8; assert (2*z+1)%3==0 and Tm((2*z+1)//3)==z; okm+=1
print('immediate gain holds: 3n+1 cases',okp,' 3n-1 cases',okm)
# (b) The budget is where the sign enters: x_N/x_0 = 3^A 2^-N prod(1 + s/(3y)), s=+1 or -1.
#     With 3^A < 2^N (the critical counts), x_N >= x_0 needs the product > 1, impossible for s=-1.
N,A=217976794617,137528045312
print('N log2 - A log3 =',Dc(N)*Dc(2).ln()-Dc(A)*Dc(3).ln(),'> 0, so for 3n-1 x_N < x_0 always: hypotheses empty')
# (c) The mirror cycle 5 -> 7 -> 10 -> 5 has gaps 1,2 forever (never two consecutive evens), every prefix
#     multiplier 3^a/2^n > 1, and its round trip 9/8 > 1, so 'no 00 forever' is possible for the mirror:
x=5; seq=[x]
for _ in range(30): x=Tm(x); seq.append(x)
par=[s&1 for s in seq[:-1]]
assert all(not (par[i]==0 and par[i+1]==0) for i in range(len(par)-1))
a=0
for n,p in enumerate(par,1):
    a+=p; assert F(3**a,2**n)>1
print('mirror cycle',seq[:4],'no adjacent evens in 30 steps, all prefix multipliers > 1')
