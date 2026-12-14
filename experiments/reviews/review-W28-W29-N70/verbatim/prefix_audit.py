from pathlib import Path
from crossings import step


def check(k,x):
    b=1<<k
    y=x
    for i in range(k):
        y=step(y)
        if y<=b:return False
    p=1
    while 2*p<=y:p*=3
    assert 2*p<3*y<6*p
    assert 0<3*(b*y-x*p)<(k+1)*p
    return True


if __name__=='__main__':
    if not __debug__:raise RuntimeError("Use assertions")
    import sys
    print(sum(check(k,x) for k in range(2,21)
              for x in range((2*(1<<k)//3)|3,1<<k,4)))
    starts={int(row.split()[2]) for row in Path(sys.argv[1]).read_text().splitlines()}
    assert all(check(29,x) for x in starts)
    print(len(starts))
    x=479707247
    y=x
    a=0
    for i in range(29):
        a+=y%2
        y=step(y)
    p=3**a
    candidates=[v for v in range((1<<29)*y//p-11,(1<<29)*y//p+1)
                if v%4==3 and 0<3*((1<<29)*y-v*p)<30*p]
    print(a,y,candidates)
    for v in candidates:
        z=v
        for i in range(29): z=step(z)
        print(v,z)
