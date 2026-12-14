from collections import Counter
def step(x):
    return (3*x+1)//2 if x%2 else x//2
def follow(x,n):
    c=0
    for i in range(n):
        c+=x%2
        x=step(x)
    return x,c

cases=Counter()
sample={}
for u in range(1,2**20,2):
    if u%3==0 or (3*u+1)%8:continue
    g=((3*u+1)&-(3*u+1)).bit_length()-1
    y=(3*u+1)>>g
    if u%3==2:
        r,n=2,3
    elif g>=5:
        r,n=13,5
    elif g==4:
        r,n=0,5
    else:
        a=y
        k=0
        while a%2:
            a=step(a)
            k+=1
        r,n=(4 if a%4==0 else 0),5+k
    v=(u-r)//3 if r else u+1
    assert v>0
    X,c=follow(u,n)
    assert follow(v,n)==(X,c+int(r>0)),(u,g,v,n,r)
    if not r:
        assert (2*u+1)%3==0 and follow((2*u+1)//3,n+1)==(X,c+1)
    key=(min(g,5),r)
    cases[key]+=1
    sample.setdefault(key,(u,v,n,X))
print(cases,sample,sum(cases.values()))
