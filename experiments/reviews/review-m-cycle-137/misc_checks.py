
from decimal import Decimal, getcontext
getcontext().prec = 60
d = Decimal(3).ln()/Decimal(2).ln()
print('delta', d)
print('ln delta', d.ln(), ' e^0.46057', Decimal('0.46057').exp(), ' 1.000001*delta', Decimal('1.000001')*d, ' ok', Decimal('1.000001')*d < Decimal('0.46057').exp())
print('13.3*0.46057 =', Decimal('13.3')*Decimal('0.46057'), '< 9 ln2 =', 9*Decimal(2).ln())
print('log2(140) =', Decimal(140).ln()/Decimal(2).ln())
K=205632218873398596256; P=325919355854421968365
lam = (P*Decimal(2).ln() - K*Decimal(3).ln())
print('candidate (K,P): X*Lambda =', lam*2**71, ' P-K*delta =', P-K*d)
s2048=s2075=0
for line in open('../../friends/m-cycle-112/shapes.log'):
    u,m,tot,rem,*rest=map(int,line.split())
    if u==2048: s2048+=rem
    else: s2075+=rem
print('shapes after filters: 2048 ->', s2048, ' 2075 ->', s2075)
print('g upper 0.584962500721156182 vs true', d-1)
