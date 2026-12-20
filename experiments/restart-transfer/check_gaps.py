"""Independent exact checks of the long-gap inequality for finite row words."""
from math import isqrt


def check(limit):
    cases=0
    starts=0
    for a in range(limit+1):
        x,p=13,27
        for i in range(a):
            t=1-x%2
            y=(3*(x+p*t)-1)//2
            assert 100*abs(y-3*x)>=7*3*p
            x,p=y,3*p
        v=x
        jumps=a
        history=list(range(a+1))
        blank=0
        for b in range(1,limit+1):
            e=(-v*p)%8
            w=(v+p*e)//8
            if 100*abs(v-w)>=7*p:
                jumps+=1
                blank=0
            else:
                blank+=1
                assert blank<a+3
            history.append(jumps)
            v=w
            assert 0<v<p and jumps>=a+b//(a+3)
            d=a+b+1
            k=isqrt(4*d+11)-4
            H=(k*k+8*k+4)//4
            assert 0<=H<d and history[H]>=k
            if b==limit:
                # Replay this longest prefix via independently obtained
                # low bits of the corresponding ordinary start.
                y=9**b*v
                s=y
                for _ in range(b):
                    assert y%9==0
                    y=8*(y//9)
                for _ in range(a):
                    assert (2*y+1)%3==0
                    y=(2*y+1)//3
                assert y%27==13
                for _ in range(a):
                    assert y%2
                    y=(3*y-1)//2
                for _ in range(b):
                    assert y%8==0
                    y=9*(y//8)
                assert y==s
                starts+=1
            cases+=1
    print("Checked",cases,"two-run prefixes and",starts,"ordinary realizations.")


if __name__=="__main__":
    assert __debug__
    check(240)
