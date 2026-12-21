"""Independent integer checks for the two-minimum proof. Requires Python 3."""
from fractions import Fraction

def shortcut(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2

def ordinary(x):
    return x//2 if x % 2 == 0 else 3*x+1

def small():
    last = []
    for x in range(1,80):
        y=x
        for i in range(73):
            if y <= 2:
                last.append((i,x))
                break
            y=shortcut(y)
        else:
            raise AssertionError(x)
    assert len(last) == 79 and max(last)[0] == 72
    print("Starts 1 through 79 all enter {1,2} by step",max(last)[0],
          "with equality for", [x for i,x in last if i == 72])

def short():
    # No carried guess for the exponent. Use the full integer's binary length.
    tightest=None
    failures=[]
    for k in range(2,4500):
        b=3**k
        d=b.bit_length()
        assert (1 << (d-1)) < b < (1 << d)
        gap=(1 << d)-b
        bound=(1 << (k//3))-1
        if gap*bound <= 3*b:
            failures.append((k, (3*b)//gap))
        scale=max(80,bound)
        assert gap*scale>3*b
        if tightest is None or gap*scale*tightest[1] < b*tightest[0]:
            tightest=(gap*scale,b,k,d)
    u,v,k,d=tightest
    print("Checked 4498 total odd counts using exact integer powers.")
    print("Smallest separation ratio at K =",k,"and D =",d,"is",Fraction(u,3*v))
    print("Without the small-start check, remaining (K, floor(3*3^K/gap)) pairs:",failures)
    assert max(w for _,w in failures) < 80

def long():
    b=6*10**306*(8*1500)**14
    assert b+1 < 2**1500
    assert 101**14 < 2*100**14
    print("Long-range base and induction comparison passed.")

def transitions():
    # Exhaust both the ordinary/shortcut alignment and successive ascent and
    # descent formulas. These examples are not a substitute for the Lean proofs.
    for m in range(1,10001):
        x=m
        y=m
        t=0
        for j in range(40):
            assert x==y and t<=2*j
            if x%2:
                x=ordinary(x)
                t+=1
                assert x==2*shortcut(y) and t<2*(j+1)
            x=ordinary(x)
            t+=1
            y=shortcut(y)
        if m%2==0:
            continue
        n=m
        k=l=0
        while n%2:
            n=shortcut(n)
            k+=1
        while n%2==0:
            n=shortcut(n)
            l+=1
        assert 2**k<=m+1 and n+1<=(m+1)**2
        assert 2**(k+l)*n+2**k==3**k*(m+1)
    print("Checked 5000 complete rises and falls and 400000 shortcut transitions.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    small()
    short()
    long()
    transitions()
