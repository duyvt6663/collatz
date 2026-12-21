"""Check the consecutive-return construction without using Lean or external packages."""
from fractions import Fraction
from itertools import product


def F(x):
    if x % 2:
        return (3*x-1)//2
    assert x % 8 == 0
    return x*9//8


def edge(b, p, row):
    w = 2 if row == 'A' else 8
    d = next(k for k in range(w) if (b+k*p) % w == int(row == 'A'))
    return F(b+p*d), p*(3 if row == 'A' else 9), d, w


def representative(word):
    t = 0
    b, p, power = 13, 27, 1
    for letter in word:
        b, p, d, w = edge(b, p, letter)
        t += power*d
        power *= w
    y = 9+18*t
    x = F(y)
    for letter in word:
        assert x % 2 == int(letter == 'A')
        x = F(x)
    assert x == b
    return y


def solve(b, word):
    # 3^(1+6m) over the residue class 3 mod 8.
    y = representative(word)
    e = 3*len(word)+1
    n = 3*b+e
    mod = 1 << n
    target = ((8**b*y-9**b)*pow(13*9**b, -1, mod)) % mod
    assert target % 8 == 3
    a, shift = 1, 6
    val, change = 3, pow(3, shift, mod)
    for k in range(3, n):
        assert (val-target) % (1 << k) == 0
        assert (change-1) % (1 << (k+1)) == 1 << k
        if (val-target) % (1 << (k+1)):
            val = val*change % mod
            a += shift
        change = change*change % mod
        shift *= 2
    # The least positive solution suffices for the checks. Increasing a
    # by shift preserves the congruence and makes the actual y as large
    # as required.
    assert val == target and a % 6 == 1 and pow(3, a, mod) == target
    assert 1 <= a <= shift
    assert (9**b*(1+13*pow(3, a, mod))-8**b*y) % mod == 0
    # Confirm the next return's low bits generate the requested rows.
    r = (9**b*(1+13*pow(3, a, mod)) % mod) // 8**b
    assert r == y % (1 << e)
    x = F(r)
    for letter in word:
        assert x % 2 == int(letter == 'A')
        x = F(x)
    return a


def verify(a,b,c,word):
    # Replay the actual first return and both lifts with unbounded integers.
    u = 1 + (c << a)
    assert a > 0 and b > 0 and u % 18 == 9
    y = (1+c*3**a) * 9**b // 8**b
    assert y % 18 == 9 and 8**b*y == (1+c*3**a)*9**b
    # Each preceding A result is 1 modulo 3. Each B result before y
    # is even because its remaining factor is 8^j with j positive.
    x = F(y)
    p = 27*3**a*9**b
    assert x < p
    if c == 13:
        assert 2**b*x < p
    root, scale = 13, 27
    results = []
    for letter in word:
        assert x % 2 == int(letter == 'A')
        z, h, digit, _ = edge(x, p, letter)
        v, j, _, _ = edge(root, scale, letter)
        assert x % scale == root
        assert digit == 0 and z == F(x)
        old = Fraction(x,p) - Fraction(z,h)
        new = abs(Fraction(root,scale) - Fraction(v,j))
        assert 0 < old < Fraction(1, 2**b)
        results.append((old, new))
        x,p,root,scale = z,h,v,j
    return u,y,results


def check():
    count = direct = 0
    for b in range(1,6):
        for length in range(8):
            for letters in product('AB', repeat=length):
                word = ''.join(letters)
                a = solve(b,word)
                count += 1
                if a < 20000 and word:
                    verify(a,b,13,word)
                    direct += 1
    for length in (8,11,19,47,128,256):
        for word in ('A'*length,'B'*length,('ABBA'*length)[:length]):
            solve(12,word)
            count += 1
    print('Consecutive-return congruences', count, 'full integer replays',direct)
    for a,b,c,n in ((21,4,901,3),(356,5,3791,10),(18650,4,1703,12)):
        u,y,results = verify(a,b,c,'A'*n)
        assert all(old < Fraction(1,24) and new >= Fraction(1,10)
                   for old,new in results)
        if n==3:
            print('Integer example',u,'next return',y)
            for j,(old,new) in enumerate(results):
                print('Aligned step',j,'original',old,'restarted',new)
        print('A steps',a,'B steps',b,'consecutive jumps masked',n)
    # Test the six-phase formula at high precision.
    x,p = 13,27
    for i in range(1024):
        assert 9*(x-1)==(4,2,1,5,7,8)[i%6]*p
        z,s,_,_ = edge(x,p,'A')
        assert 10*abs(x*s-p*z)>=p*s
        x,p=z,s
    print('Constant A restart checked steps',1024)


if __name__ == '__main__':
    check()
