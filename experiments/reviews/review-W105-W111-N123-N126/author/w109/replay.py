from fractions import Fraction as F

def T(y):
    return y//2 if not y%2 else (3*y+1)//2

def path(y,n):
    bits=''
    for _ in range(n):
        bits+=str(y%2)
        y=T(y)
    return bits,y

def check(u):
    assert u%16==15
    a,v=path(u,4)
    b,w=path(4*u-1,6)
    assert (a,b)==('1111','110110')
    assert w==(81*u+1)//16==v-4
    if u%32==31:
        assert path(4*u+5,6)[0]=="101010"
        assert path(4*u-1,7)==("1101101",(243*u+19)//32)
        assert path(4*u-1,7)[1]==path(u,5)[1]-6
    assert path(2*u-1,2)==('10',T(u)-1)
    if u%3==0:
        assert [m for m in range(4*u-2,4*u+5) if m%3==2]==[4*u-1,4*u+2]
        assert path((8*u+3)//3,3)==('101',3*u+2)

for u in range(15,2**20,16):
    check(u)
r=F(2,3)
assert 12*r**6/(1-4*r**6)==F(768,473)<2
assert 4*r**3/(1-2*r**3)==F(32,11)<3
assert 2/(4*r**4)==F(81,32)<4
print("65,536 identities and all contraction bounds passed")
assert 12*r**5/(1-4*r**5)==F(384,115)<4
