from cycles import P, Q, UNIT, ln_bounds
from fractions import Fraction as F

B = 2075 * UNIT

def witness(w):
    # Prescribe cumulative divisions s_j = floor(log2(3^j)).
    s = c = 0
    for j in range(1, w+1):
        c = 3*c + 2**s
        s = (3**j).bit_length()-1
    mod = 2**(s+1)
    residue = ((2**s-c)*pow(3**w, -1, mod)) % mod
    return B + (residue-B) % mod

def check():
    l2,u2 = ln_bounds(2)
    l3,u3 = ln_bounds(3)
    lo,hi = P*l2-Q*u3, P*u2-Q*l3
    assert 0 < lo < hi
    raw_lo, raw_hi = Q/(3*hi*UNIT), Q/(3*lo*UNIT)
    base_lo = 1/(2*u2)+F(1,Q)
    assert raw_lo*(base_lo-F(1,4)) > F(208554,10)
    assert base_lo-2075/raw_lo > F(67445,100000)
    assert F(2075,1)/raw_lo < F(47,1000)
    for deficit in (565835263630,0):
        loss = (70-F(deficit,Q))/984
        upper = raw_hi*(1/(2*l2)+F(1,Q)-loss)/(1-12*hi)
        lower = raw_lo*(base_lo-loss)
        assert upper-lower < F(1,100000)
        print('deficit',deficit,'coefficient',float(upper))
    k,l = 72057431991 + 5*Q, 114208327604 + 5*P
    assert l*Q-k*P==1 and k<890638885193 and l<1411629234715
    assert 0 < l*l2-k*u3 < l*u2-k*l3 < F(k,3*B)
    n = witness(44)
    x = n
    total = F(0)
    for j in range(44):
        assert B <= n <= x < 3*B and x%2
        total += F(B,x)
        x = 3*x+1
        x //= x & -x
        assert n < x < 3*B
    print('start',n,'mean B/x',float(total/44))
    for j in range(45, 501):
        x = 3*x+1
        x //= x & -x
        if x < B:
            print('first below B',j,x)
            return
    raise AssertionError('no exit found')

if __name__=='__main__':
    check()
