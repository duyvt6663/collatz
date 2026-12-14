from fractions import Fraction as F
from itertools import product
from math import comb
X,Y="1112222","11112222222"
words=[X*i+Y+X*(6-i) for i in range(7)]
shapes={(''.join(triple))[j:j+60] for triple in product(words,repeat=3) for j in range(53)}
assert len(shapes)==290
A,B=137528045312,2075<<60
rho=F(2**94,3**60)
bins=[9826742,29488560,68799541,147446393,304690309,619174504,1248201459,2506264087,5022438780,10054704375]
baseline=F(1,1024)
U=baseline*(A-bins[-1])+sum(F(b-a,2**i) for i,(a,b) in enumerate(zip([0]+bins,bins)))
need=(1-rho+baseline)*6449588823-60*(1-baseline)-U
def phase(h):
    p=F(3)**h
    while p<1:p*=2
    while p>=2:p/=2
    return 1/p
cap=max(sum(phase(j-i) for j in range(60)) for i in range(60))/(1-F(60,3*B))-60*baseline
assert 1024*B<2*3**60
print(float(need),float(cap),need//cap+1)
for k in range(6):
    ball=len(shapes)*sum(comb(60,j) for j in range(k+1))
    print(k,ball,(need-ball*(1-baseline))//cap+1)
S=['1111222212122122','1111222212221222','1111222211221222','1111222212122222']
other={(''.join(t))[i:i+60] for t in product(S,repeat=5) for i in range(16)}
assert len(other)==3456 and len(shapes|other)==3746
for a,b in [(3,3),(4,4),(5,3),(4,3),(5,2)]:
    volume=sum(size*sum(comb(60,j) for j in range(d+1)) for size,d in [(290,a),(3456,b)])
    print(a,b,volume,(need-(1-baseline)*volume)//cap+1)
