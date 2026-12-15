"""Hercher checks, using outward rational bounds. Run without -O."""
from fractions import Fraction as F
from functools import cache

def ln_interval(t):
    # log((1+t)/(1-t)) for 0<t<1
    s = sum(2*t**i/i for i in range(1,255,2))
    return s, s + 2*t**255/(255*(1-t*t))

L, U = ln_interval(F(1,3))
a,b = ln_interval(F(1,5))
scale = 10**110
D = 1 + (a*scale//U)*F(1,scale)
E = 1 + (b*scale//L+1)*F(1,scale)
assert D < E and E-D < F(1,10**108)
L = F(int(L*scale),scale)
U = F(int(U*scale)+1,scale)

def first(w):
    # Stern-Brocot. Check classification against both ends of each interval.
    p,q,r,s = 1,1,2,1
    while True:
        x,y = p+r,q+s
        f = F(x,y)
        if f < D:
            p,q = x,y
        elif f > E+w:
            r,s = x,y
        else:
            assert E < f < D+w
            return y

@cache
def geom(s):
    # rounded up, avoids large powers
    if not s:
        return F(0)
    return 1 + F(-((-geom(s-1)*E*scale)//1), scale)

def width(m,k,X,s,shift=False):
    v = F(k*s,m)/geom(s)
    if shift:
        assert m==s
        v = 1 + F(k-m)/geom(s)
    h = min(int(v),512)
    assert (1<<h)*97 > 162*X
    # (2^v-1)^delta >= 3^(h-1)
    t = F(3,(1<<h)-1) + F(3*(s-1),3**(h-1))
    if m-s==1:
        t += F(3,X)
    if m-s>=2:
        t += F(97*(m-s)+73,54*X)
    return t/(3*L*k)

def hercher(m, units):
    X = units<<60
    k = 1
    while True:
        w = min(m/(3*L*k*(704<<60)),97*m/(54*X*3*L*k))
        for s in range(1,m+1):
            if k*s < m*geom(s)*((2*X).bit_length()-1): # optional skip
                break
            if (1<<min(int(F(k*s,m)/geom(s)),512))*97 > 162*X:
                w = min(w,width(m,k,X,s))
        n = first(max(w,F("1e-60")))
        if n<=k or (m<=111 and k>F("1.4784")*m*E**m):
            return k
        k=n

def calibration():
    X=704<<60
    # independent seed from Lambda < m/X
    k=1
    for _ in range(2):
        k=first(91/(L*k*X))
    assert k>7*10**11
    print("seed",k)
    k=7*10**11
    for s,ws,target in zip([47,67,77,82,86,88,91],
                          ['6.9e-32','5.1e-36','4.1e-38','2.3e-39','2.3e-40','5.3e-41','1.11e-43'],
                          ['5.2e15','3.97e17','4.64e18','2.74e19','7.76e19','2.05e20','7.94e21']):
        w=width(91,k,X,s)
        n=first(w)
        if s==91:
            # Even the first summand alone exceeds the printed width.
            for kk in (k,prev):
                v_hi=kk/sum(D**i for i in range(91))
                assert v_hi<F('75.6') and F(1,2**75)*F(659,1000)/(U*kk)>F(ws)
                assert 659**5*8<1000**5
            w=width(91,k,X,s,True)
        assert w<F(ws) and n==first(F(ws))==first(w) and n>F(target)
        print("m2",s,"K in",k,"width <=",format(float(w),'.8g'),"printed",ws,"K >=",n)
        k,prev=int(F(target)),n
    assert F('1.4784')*91*E**91 < F('2.2e20') < k
    for m,target in [(98,'7.76e19'),(117,'2.74e19'),(369,'4.64e18'),(4366,'3.97e17'),
                     (17096,'1.30e17'),(802380,'5.26e15'),(1070000,'4.78e15'),
                     (1890000000,'1.64e12'),(2180000000,'8.90e11'),(13400000000,'1.37e11')]:
        n=hercher(m,704)
        print('Cor24',m,n)
        assert n>F(target)
    assert first(1/(3*L*X))==72057431991
    assert first(1/(3*L*(3781<<60)))==137528045312
    print('Cor29 denominator from the 3781-unit comparison',137528045312)
    print('Calibration passed')

if __name__=='__main__':
    assert __debug__
    calibration()
    for u in [2048,2075]:
        for m in range(91,112):
            n=hercher(m,u)
            print(u,m,n, 'excluded' if n>F('1.4784')*m*E**m else 'open')

    for m, power in [(92,74), (101,77)]:
        for p in (power-1,power):
            n=hercher(m,1<<(p-60))
            excluded=n>F('1.4784')*m*E**m
            assert excluded==(p==power)
            print('sensitivity',m,'2^'+str(p),n,'excluded' if excluded else 'open')
