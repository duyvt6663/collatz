from fractions import Fraction as F
from itertools import product
from subprocess import check_output
G=['1111222212122122','1111222212221222','1111222211221222','1111222212122222']
A,N,B=137528045312,217976794617,2075<<60
assert A%16==0 and 25*A<16*N<26*A
def residue(g):
    b=k=0
    for t in map(int,g):
        b=3*b+2**k
        k+=t
    return ((2**k-b)*pow(3**len(g),-1,2**(k+1)))%2**(k+1)
for i,g in enumerate(G):
    assert len(g)==16 and sum(map(int,g))==25+i%2
    assert g.startswith('11112222')
    x=F(1)
    values=[x]
    for t in map(int,g):
        x*=F(3,2);values.append(x)
        if t==2:x/=2;values.append(x)
    assert min(values)==min(1,x) and max(values)==values[5]==F(243,32)
assert min(residue(''.join(w)) for w in product(G,repeat=4))==21797758256626968117399090719>2**94
def loglo(x):
    t=F(x-1,x+1)
    return sum(2*t**j/j for j in range(1,221,2))
d=N*loglo(2)-A*loglo(3)
e=d+F(N,10**60)
assert d-F(A,10**60)>0 and e<F(A,48*B+1)
assert F(101,100)*(1-e)>1 and F(202,100)*F(243,32)/(1-F(A,3*B))<16
tests=set()
for blocks in product(G,repeat=5):
    g=''.join(blocks)
    for i in range(16):
        length=0
        for j in range(i,len(g)):
            length+=int(g[j])
            tests.add(g[i:j+1])
            if length>=83:break
        assert length>=83
ans=check_output(['./speed'],input='\n'.join(sorted(tests))+'\n',text=True).split()
print(len(tests),max(map(len,tests)),ans.count('1'))
assert len(ans)==len(tests) and set(ans)=={'0'}
