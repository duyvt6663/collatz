"""Exact checks for IntervalGap.md. No permanent label queries."""


def advance(a,b,t):
    # Shortcut iteration on the entire progression a*v+b.
    for _ in range(t):
        assert a%2 == 0
        if b%2:
            a,b = 3*a//2,(3*b+1)//2
        else:
            a,b = a//2,b//2
    return a,b


ROWS = [(0,-15,7),(2,-16,7),(3,-16,6),(5,16,7),(7,-16,6)]


def check():
    good = {z for z,_,_ in ROWS}
    assert all(z in good or (z+1)%8 in good for z in range(8))
    for z,d,t in ROWS:
        assert abs(d)<=16
        left = advance(128,16*z-1,t)
        right = advance(243*128,243*16*z+d,t)
        assert left==right
        print(z,d,t,left)
    cases = 0
    for r in range(4,21):
        for i in range(3*r+2):
            for q in range(r+1):
                a = 3**i << r
                b = -(1<<(r-q))
                assert advance(a,b,r)==(3**(i+q),-1)
                cases += 1
    print('Five affine meetings and',cases,'affine run lifts passed.')


if __name__=='__main__':
    assert __debug__
    check()
