"""Exact checks of dyadic phase images by direct interval union and independent odd steering."""
from fractions import Fraction as Q
from itertools import product

a = Q(8,9)
r = 1/a

def image_width(h,k):
    # At each admissible residue, the weighted tails after k bits fill [0,a**k].
    # This follows from overlap of the two contractions on [0,1].
    d = 8**k
    t = Q(h,d)
    width = t*a**k
    if width >= 1:
        return Q(1)
    starts=[]
    for bits in product((0,1), repeat=k):
        c=0
        for j,b in enumerate(bits):
            c=9*c+b*8**j
        z=(-c*pow(9**k,-1,d))%d
        starts.append((t*(z+Q(c,9**k)))%1)
    starts.sort()
    gaps=[v-u for u,v in zip(starts,starts[1:]+[starts[0]+1])]
    return 1-max(Q(0),max(gaps)-width)

cases=0
for k in range(1,8):
    for h in range(1,101):
        w=image_width(h,k)
        t=Q(h,8**k)
        if t in {r**j/8 for j in range(k+1)}:
            assert w==Q(2,9)
        elif t in {r**j/64 for j in range(k+1)}:
            assert w==Q(20,81)
        else:
            assert w>Q(20,81), (t,w)
        cases+=1
print(cases,'dyadic character tests passed')
for m in (5,7,11,13,25,35):
    u=pow(8,-1,m)
    rm=9*u%m
    p=1
    while pow(rm,p,m)!=1:
        p+=1
    for z in range(m):
        got=set()
        for count in range(m):
            v=z
            for j in range(p*(m-1)):
                b=(j%p==p-1 and j//p<count)
                v=(9*v+b)*u%m
            got.add(v)
        assert len(got)==m
    print('all steering pairs passed modulo',m)
