from fractions import Fraction as F

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def walk(x,n):
    states=[x]
    for _ in range(n):
        states.append(step(states[-1]))
    return states

def measure(path,i,h):
    b=sum(x%2 for x in path[i:i+h])
    g=F(3**b,2**h)
    return b,g,path[i+h]-g*path[i]

p=walk(4395,32)
pairs=[]
for t in (5,24):
    row=[measure(p,t+s,6) for s in (0,2)]
    assert all(b==4 for b,g,e in row)
    pairs.append([int(64*e) for b,g,e in row])
assert pairs==[[179,130],[170,103]]
assert F(179-103,2*64)==F(19,32)>F(1,2)
assert F(130-103,2*64)==F(27,128)<F(1,2)
print('Two rows of numerators',pairs)
cases={'00':0,'10':0,'11':0}
for x in range(3,4097):
    path=walk(x,48)
    h=24
    if path[h]%2==0:
        continue
    b,g,e=measure(path,0,h)
    r=0
    while (path[r]%2,path[h+r]%2)==(0,1):
        r+=1
    key=str(path[r]%2)+str(path[h+r]%2)
    cases[key]+=1
    i=r-int(key=='10')
    j=r+1
    assert i>=0
    b1,s,f=measure(path,i,h)
    b2,t,k=measure(path,j,h)
    assert b1==b2==b+i and s==t==g*3**i
    assert f==F(3,2)**i*(e+1)-1
    if key=='11':
        assert k-f==F(3,2)**r*(e+1-2**r*g)/2
    elif key=='00':
        assert k==f/2
    else:
        assert k==F(3,4)*f+F(1,4)-s/2
assert min(cases.values())>0
print('Paired slide identities',cases)
