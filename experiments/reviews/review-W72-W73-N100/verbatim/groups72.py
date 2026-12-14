from collections import Counter,defaultdict
from pathlib import Path
from math import log,cos,pi

rows=defaultdict(list)
for line in Path('nested72.txt').read_text().splitlines():
    d,b,w,c,v=map(int,line.split())
    rows[d].append((str(b)+bin(w)[3:],c,v))

def residue(w):
    mod=8**len(w)
    return sum(int(x)*8**i*pow(9,-1-i,mod) for i,x in enumerate(w))%mod

def census(d):
    a=Counter()
    for w,c,v in rows[d]:
        for i in range(len(w)):a[i]+=c
    return a

def profiles(d,j,q):
    # Include the letter before the known block. Exclude already dead classes.
    p=defaultdict(lambda:[0,0])
    for w,c,v in rows[d]:
        if len(w)>j+q:
            a=p[w[j:j+q+1]]
            a[0]+=c
            if len(w)>j+q+1:a[1]+=c
    return dict(sorted(p.items()))

def rates(d,j,q):
    a=profiles(d,j,q)
    for b in '10':
        g=[t for w,t in a.items() if w[-1]==b]
        if not g:continue
        n=sum(t[0] for t in g)
        m=sum(t[1] for t in g)
        p=[y/x for x,y in g]
        yield b,n,m,100*m/n,100*min(p),100*max(p)

if __name__=='__main__':
    for d in range(12,39):
        c=census(d)
        print(d,*c.values(),0)
    print('d j q last total success rate min max')
    for d in [24,28,32,34,36,38]:
        for q in (2,3,4):
            for j in range(5):
                for b,x,y,z,m,M in rates(d,j,q):
                    print(d,j,q,b,x,y,'%.4f %.4f %.4f'%(z,m,M))
    print('classes')
    for w,(x,y) in profiles(38,0,2).items():
        print(w[0],residue(w[1:]),w[1:],x,y,round(100*y/x,5))
    print('last survivors')
    for d in range(30,39):
        c=census(d)
        for w,k,v in rows[d]:
            if len(w)==len(c):print(d,w,k,v)
    rho=log(8)/log(9/8)
    print('exponent',-log(1-.4*(1-cos(pi/17)))/(4*log(1+rho)))
