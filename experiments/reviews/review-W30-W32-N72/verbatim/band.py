from fractions import Fraction
from crossings import step


def stopped_mass(x,B,H,n):
    if x>H:return 1<<n
    if x<=B or n==0:return 0
    # Both branches are formal, without rounding. x is a Fraction.
    return stopped_mass(x/2,B,H,n-1)+stopped_mass((3*x+1)/2,B,H,n-1)


def check(k,h):
    n=k-7
    B=1<<k
    H=B<<h
    W=3<<n
    successes=covered=0
    for j in range(1,44):
        u=B+j*W
        count=0
        for y in range(u-W+1,min(u,2*B-1)+1):
            if y%3==0:continue
            v=y
            for i in range(n):
                v=step(v)
                if v<=B:break
                if v>H:
                    count+=1
                    break
        words=stopped_mass(Fraction(u),B,H,n)
        assert count<=2*words
        assert words*(4*H-2*B)<=(1<<n)*(4*u-2*B+n)
        successes+=count
        covered+=2*words
    assert covered*(1<<h)*57344<=44763*B
    return successes,covered


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    for k in range(8,19):
        for h in range(2,9):
            a,b=check(k,h)
            if k==18:print(k,h,a,b)
