
def T(x): return (3*x+1)//2 if x&1 else x//2
def walk(x,n):
    s=[x]
    for _ in range(n): x=T(x); s.append(x)
    return s
from fractions import Fraction as F
Y=144874036218; x=128776921083
a=walk(x,37); print('N316 example: date36',a[36],'date37',a[37])
def first(D,Y,nmax):
    level={D}
    for r in range(nmax+1):
        if any(w<=Y for w in level): return r
        new=set()
        for w in level:
            new.add(2*w)
            if (2*w-1)%3==0 and ((2*w-1)//3)&1: new.add((2*w-1)//3)
        level=new
    return None
print('first dates', first(a[36],Y,36), first(a[37],Y,37), 'K=3^13/2^19=',F(3**13,2**19), float(F(3**13,2**19)))
print('H mod 9 in W230 examples:', 62865211321%9, 272323497741627619449991553237243983%9)
