"""Integer/rational replay of the 1.660 bound in cap.md. Python 3.10+."""
from fractions import Fraction as Q
from math import isqrt
assert __debug__
def shortcut(n):
    return (3*n+1)//2 if n%2 else n//2
for p in range(1,2001):
    u=p
    for _ in range(1000):
        if u==1:break
        u=shortcut(u)
    assert u==1
P=2000
x0,x1=Q(1259,1000),Q(1358,1000)
assert x0**3<2<Q(5,2)<x1**3
assert (Q(8,3)+Q(1,P))**3<19
assert (Q(16,3)+Q(3,P))**3<64*Q(19,8)
assert (Q(3,2)**4)*(1+Q(1,P))<4*Q(1334,1000)
assert Q(1334,1000)**3<Q(19,8)
assert Q(3,2)**3*(1+Q(1,P))<4
assert (3*x1+Q(1,P))/4<Q(5,4)
assert (9*x1+Q(5,P))/8<Q(1587,1000)
assert Q(1587,1000)**3<4
assert (3*x1+Q(1,P))/2<Q(208,100) and Q(208,100)**3<9
assert (Q(243,256)*(1+Q(1,3*P))**6)<1
assert Q(3,2)**2*4*(1+Q(1,P))<8*x0
assert Q(3,2)**3*2*(1+Q(1,P))<8*x0
assert Q(3,2)**3*Q(5,2)/8<4
assert Q(3,2)**6*Q(5,2)/8<4
assert Q(3,2)**9*Q(5,2)/8<16
for z in range(1,18,2):
    p=3*z
    u,f=8*z+1,16*z+1
    assert shortcut(shortcut(u))==2*p+1 and shortcut(shortcut(f))==4*p+1
    if u%3==1: w,l=(4*u-1)//3,2
    elif u%3==2: w,l=(2*u-1)//3,1
    else:
        assert f%3==2
        w,l=(2*f-1)//3,1
    assert w%2 and w<2*u
    assert (shortcut(w) if l==1 else shortcut(shortcut(w)))==(f if u%3==0 else u)
print('Small starts and arithmetic checks passed')
q=Q(221,2500)
beta=1-1/(16*q)
K=512*(1-q)/(1-8*q)
g=Q(166,100)
assert Q(9,16)*(1-q)/(1-8*q)/beta<Q('2.445')**2
assert Q('2.445')**6 <16*g**6
def cube_lower(t):
    # Exact downward rounding to nine decimal places.
    a,b=0,3*10**9
    assert 0<t<27
    while b-a>1:
        m=(a+b)//2
        if t.denominator*m**3<=t.numerator*10**27:a=m
        else:b=m
    return Q(a,10**9)
def three():
    rows=0
    for a in range(1,4):
        for b in range(a,12):
            for c in range(b,32):
                s1=7+2*a*a+b*b
                s2=s1+18+c*c+b*b
                t=max(Q(a*a+1+(a>=2)),Q(s1,8),Q(s2,64))
                if (a,b,c) in [(1,2,9),(1,2,10),(1,3,8),(1,3,9),(1,3,10)]:
                    t=max(t,Q(5,2))
                if t>=16:continue
                C=s2+9+(c-a)**2+2*(a*a+(a+b)**2+q*(b+c)**2)
                assert 4*C<=K*t
                r=cube_lower(t)
                X=Q(256,3)*g*r*r-64*a-16*b-4*c
                Y=Q(15,16)*X-b-Q(c,4)
                assert X>0 and Y>0
                assert beta*(X**2+q*Y**2+q*q*Q(50,16)*X*X)+C>K*t,(a,b,c,t)
                rows+=1
    print('Three-index profiles',rows)
three()
# C1 tail losses for k>=5, with sqrt(5/2)<1.582 and 1/(1-1/sqrt(2))<3.42.
loss=(0,20,52,112)
assert Q('1.582')**2>Q(5,2)
assert (1-1/Q('3.42'))**2>Q(1,2)
def sqrt_up(t):
    return Q(isqrt((t*10**18).__floor__())+1,10**9)
for d in (1,2,3):
    y=Q(3,2)**(3*d)
    diff=Q('1.582')*Q('3.42')*256*(sqrt_up(y/Q(3,2)**3/8**6)+sqrt_up(y/8**5))
    assert diff<loss[d]-loss[d-1]
assert 7+2+9+18+100+9+16==161>64*Q(5,2)
assert 36**2>512*Q(5,2) and 102**2>4096*Q(5,2)
def five(b,c):
    # i=3 and i=4 prices. k<=3 in rows 1 through 3, row 0 through i.
    seen=0
    worst=None
    s1=9+b*b
    s2=s1+18+c*c+b*b
    for e in range(c,36):
        B=1+b*b
        L=B+c*c
        R=L+e*e
        V=2*(1+(1+b)**2)
        i3=R+L+2*B+V+62
        for f in range(e,102):
            W=V+2*(b+c)**2
            i4=R+f*f+R+2*L+W+64
            t=max(Q(2),Q(s1+(b==3),8),Q(s2,64),Q(i3,512),Q(i4,4096))
            if t>=Q(5,2):continue
            # Rows 1,2,3 at k=4 have lower bounds f,f-1,f-4.
            C=(2*R+2*f*f+2*R+q*((f-1)**2+(f-4)**2)
               +W+2*(e+c)**2+2*q*(f+e)**2+91)
            assert 4*C<=64*K*t
            r=cube_lower(t)
            X=Q(4096,3)*g*r*r-1024-256*b-64*c-16*e-4*f
            assert X>loss[-1]
            cost=sum(q**s*(X-l)**2 for s,l in zip([0,1,2,2],loss))
            cost+=2*q*q*(Q(5,4)*X+f)**2
            gap=beta*cost+C-64*K*t
            assert gap>0,(b,c,e,f,t,gap)
            seen+=1
            if worst is None or gap<worst[0]:worst=(gap,e,f,t)
    print('Five-index prefix',(1,b,c),'profiles',seen,'least gap >',int(worst[0]),'at',worst[1:])
for b,c in [(2,9),(2,10),(3,8),(3,9)]:five(b,c)
print('Strict upper',g)
