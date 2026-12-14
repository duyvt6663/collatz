U='1110110110110110110110101010101101111'
V={6:'1101001111111111111111101011011000000',
   4:'1010111111111111111111100011011000000',
   5:'0110111111111111111111100011011000000'}
def coeff(w):
    c=0
    for i,b in enumerate(w):
        if b=='1': c=3*c+2**i
    return c
def rep(w,r):
    m=2**len(w)
    x=(-coeff(w)*pow(3**w.count('1'),-1,m))%m
    return x+m*((r-x)*m%3)
def run(x,w):
    for b in w:
        assert x>0 and x%2==int(b)
        x=(3*x+1)//2 if x%2 else x//2
    return x
def reaches(y,n,m):
    if not m: return True
    if m>n: return False
    return ((y%3==2 and reaches((2*y-1)//3,n-1,m-1))
            or reaches(2*y,n-1,m))
assert len(U)==37 and U.count('1')==25 and '00' not in U and U[-1]=='1'
assert 3**10*2**28<3**28
for i in range(1,40):
    assert 3**(U+'00')[:i].count('1')>2**i
for c,v in V.items():
    assert len(v)==37 and v.count('1')==25
    assert 3**25*c+coeff(U)-3*coeff(v)==2**38
    assert rep(U,c)>c
    for i in range(1,38):
        w=U[:i]
        assert not reaches(run(rep(w,c),w),i,w.count('1')+1)
    for k in range(28):
        w=U+'1'*k
        x=rep(w+'00',c)
        assert not reaches(run(x,w),len(w),26+k)
        assert run(x,w+'00')==run((x-c)//3,v+'1'*k+'01')
print('all seed classes and first-loss checks passed')
for c,v in V.items():
    for r in range(9):
        for k in range(28):
            w=v+'1'*k
            m=2**len(w)
            z=rep(w,r)
            z+=m*((r-z)*pow(m,-1,9)%9)
            Z=run(z,w)
            assert Z%3==2
            assert reaches(Z,len(w),26+k)==(c==5 and r%3==1)
            assert not reaches(Z,len(w),27+k)
print('maximum gain checks passed')
