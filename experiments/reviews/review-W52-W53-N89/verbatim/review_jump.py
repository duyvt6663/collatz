from jump import loss
from pathlib import Path
def state(x,n):
    a=0
    for _ in range(n):
        if x%2:
            x=3*x+1
            a+=1
        x//=2
    return x,a

previous=1
solo=protected=total=0
for line in Path('jumps.tsv').read_text().splitlines():
    x,y,t,s,z,c=map(int,line.split())
    assert x==previous and y>x and z<y and z!=x
    assert loss(x,3,1024)==t and loss(z,3,1024)==s<=t<loss(y,3,1024)
    assert (s<t)==(c==1)
    if c>1:assert c==2 and z==2*x+1
    X,a=state(x,t-1)
    Y,b=state(y,t-1)
    assert X%2==0 and (b>a or (b==a and Y%2))
    total+=1
    solo+=s<t
    protected+=b>a
    previous=y
print(total,solo,protected)
assert loss(previous,3,1024)==395
assert loss(7,5,4096) is None
assert 5*125**38>2*128**38 and 5*125**39<2*128**39
