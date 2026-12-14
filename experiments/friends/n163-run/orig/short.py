from fractions import Fraction as F
for a,Y in [(76154559483,139105294994),(101157272571,184775702690)]:
    P=F(3**22,2**34)
    assert 5<Y/P-a<6
    x,y=a,a+4
    m=n=0
    for j in range(1,35):
        assert x!=y
        m+=x%2
        n+=y%2
        x=(x*(3 if x%2 else 1)+x%2)//2
        y=(y*(3 if y%2 else 1)+y%2)//2
        assert 3**min(m,n)>2**j
    assert m==n==22 and x==y==Y
    layer={Y:0}
    for s in range(1,28):
        layer={u:k+u%2 for v,k in layer.items()
               for u in ([2*v,(2*v-1)//3] if v%3==2 else [2*v])}
        assert F(3**max(layer.values()),2**s)<P
    print(a,Y,'OK')
    z=Y
    steps=229 if a==76154559483 else 136
    for i in range(steps):
        assert z!=1
        z=(3*z+1)//2 if z%2 else z//2
    assert z==1 and 3**22<2**35 and Y%2==0
