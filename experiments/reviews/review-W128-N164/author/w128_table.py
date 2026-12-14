from fractions import Fraction as F

def log_lower(x):
    z=F(x-1,x+1)
    return 2*sum(z**j/j for j in range(1,101,2))

# For 2,3 the remaining tail is below 1e-30.
unit=10**24
eps=F(1,10**30)
q=int(unit*log_lower(2)/(log_lower(3)+eps))
r=int(unit*(1-(log_lower(2)+eps)/log_lower(3)))
assert unit-3<=q+r<=unit

def lower_bounds(t):
    # End of the most recent odd, followed by a geometric number of evens.
    mass=[unit]
    m=1
    for _ in range(t):
        m*=3
        inv=(m+1)//2
        nxt=[0]*m
        for x,p in enumerate(mass):
            y=((3*x+1)*inv)%m
            v=p*q//unit
            while v:
                nxt[y]+=v
                v=v*r//unit
                y=y*inv%m
        mass=nxt
    # All actual futures, with the odd count recorded.
    even=[x*inv%m for x in range(m)]
    odd=[(3*x+1)*inv%m for x in range(m)]
    rows=[mass]
    best=[0]*m
    for i in range(t):
        nxt=[[0]*m for _ in range(i+2)]
        for a,row in enumerate(rows):
            for x,p in enumerate(row):
                if p:
                    nxt[a][even[x]]+=p*r//unit
                    nxt[a+1][odd[x]]+=p*q//unit
        rows=nxt
        best=[max(best[2*y%m],1+best[(2*y-1)//3] if y%3==2 else 0)
              for y in range(m)]
    weights=[0]*(t+1)
    for a,row in enumerate(rows):
        for y,p in enumerate(row):
            if p:
                assert best[y]>=a
                weights[best[y]-a]+=p
    assert unit-10**12<sum(weights)<=unit
    return [sum(weights[j:]) for j in range(1,5)]

for t in (1,3,6,9,10):
    v=lower_bounds(t)
    if t==1:
        assert v[0]<=F(r*r,unit+r)+5 and v[0]>=F(r*r,unit+r)-1000
    print(t,*(p*10**8//unit for p in v))
