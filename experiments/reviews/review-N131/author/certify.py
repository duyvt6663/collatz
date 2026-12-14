from math import comb
from fractions import Fraction as F
B,N,A,P=2075<<60,217976794617,137528045312,3**65
def log_lower(x):
    u=F(x-1,x+1)
    return 2*sum(u**j/j for j in range(1,221,2))
assert 2*F(1,2)**221/(1-F(1,4))<F(1,10**60)
assert 3*B*(N*log_lower(2)-A*(log_lower(3)+F(1,10**60)))>6449588823
assert 128*B<2*P and 31+F(66,2**26)<F((B-1)*2**37,P)<F(B*2**37,P)<32
def phase(h):
    p=F(3)**h
    while p<1:p*=2
    while p>=2:p/=2
    return 1/p
cap=max(sum(phase(j-i) for j in range(65)) for i in range(65))/(1-F(65,3*B))-F(65,128)
words,cost=map(int,open('run.txt').read().split())
assert words==sum(comb(65,k) for k in range(28))
need=(1-F(2**102,P))*6449588823-65-F(A-65,128)-F(cost,2**20)
print('residual',float(need),'groups',need//(cap+F(65,128))+1)
assert need>900000000 and need>19000000*(cap+F(65,128))
rho=F(2**102,P)
delta=1-F(N,3*B)
G=cap+F(65,128)
H=(1-rho)*G/(65*27*delta)
assert G<F(95,2) and F(7,512)<=H
p=G+64*H+(1-rho)/(3*delta)
q=(1-rho)/(9*delta)
assert p<49 and q<F(57,1000)
for name in ('run.txt','second.txt'):
    count,cost=map(int,open(name).read().split())
    assert count==words
    assert cost == (1347472347410049 if name=='run.txt' else 1146305826124599)
    gap=(1-rho)*6449588823-F(cost,2**20)-A*H-G-64*H
    print(name,float(gap),float(p),float(q),gap//p+1,gap//q+1)
    print('separated',gap//(G+64*H+(1-rho)*G)+1)
assert gap>295000000 and G+64*H+(1-rho)*G<73
assert G+64*H<F(483,10) and (1-rho)/(3*delta)<F(17,100)
assert 483*3000000//10+17*880000000//100<295000000
assert 49*6000000<295000000 and 73*4000000<295000000
