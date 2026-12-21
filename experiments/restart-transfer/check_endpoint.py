"""Exact affine checks for EndpointDescent.md. The suffix variable is arbitrary."""
M = 256*3


def steps(a,b,t):
    """T^t on every a*j+b with j>=0."""
    for _ in range(t):
        assert a%2 == 0 and a > 0 and b > 0
        if b%2:
            a,b = 3*a//2,(3*b+1)//2
        else:
            a,b = a//2,b//2
    return a,b


def split(r):
    """Return the smaller argument and, optionally, an endpoint index X."""
    if r%2 == 0:
        return steps(M,r,1),None
    if r%4 == 1:
        return steps(M,r,2),None
    if r%3 == 2:
        small = (2*M//3,(2*r-1)//3)
        assert steps(*small,1) == (M,r)
        return small,None
    a,b = M,r
    if b%16 == 11:
        a,b = steps(a,b,3)
        assert b%2 == 1 and not a%3 and b%3 == 1
        if b%4 == 1:
            return steps(a,b,2),None
    if b%16 == 3:
        return steps(a,b,4),None
    if b%16 == 15:
        X = (a//16,(b+1)//16)
        assert steps(a,b,4) == (81*X[0],81*X[1]-1)
        return X,X
    if b%32 == 23:
        return steps(a,b,5),None
    if b%32 == 7:
        X = (a//8,(b+1)//8)
        assert steps(a,b,5) == steps(81*X[0],81*X[1]-1,2)
        return X,X
    assert b%16 == 11 and r%128 == 123
    first = (4*M,4*r+5)
    second = (16*M,16*r+21)
    small = steps(*first,6)
    assert small == steps(*second,8)
    for (A,B),t in ((first,9),(second,11)):
        assert steps(81*A,81*B-1,t) == steps(M,r,7)
    return small, (first if first[1]%3 else second)


def check():
    # The positive starts in residue 1 are M*j+(M+1), except x=1.
    paid = 0
    for r in range(2,M+2):
        (a,b),X = split(r)
        assert 25*a<=24*M and 25*b<=24*r
        if X is not None:
            A,B = X
            assert A%3 == 0 and B%3 and 0 < A <= 16*M and 0 < B <= 16*r+21
            paid += 1
    assert steps(128,123,7) == (243,236)
    assert steps(512,497,6) == (72,70)
    assert steps(2048,1989,8) == (72,70)
    assert steps(81*512,81*497-1,9) == (243,236)
    assert steps(81*2048,81*1989-1,11) == (243,236)
    print(M, 'progressions checked,', paid, 'with a unit endpoint index.')
    print('Final branch checked on x=128m+123.')


if __name__ == '__main__':
    assert __debug__
    check()
