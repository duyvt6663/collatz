"""Verify exact directional identities on whole progressions and small descent cases."""

# n = a*j+b, j >= 0. Left path starts at n, right path at 3n.
ROWS = [
    (8, 3, "tddT+tddTdT+ttDDTd", "tDtddddddddTT-tDt"),
    (72, 7, "tddTTdT+", "tddTdTT"),
    (72, 31, "tddTTddT+", "tddddTTT"),
    (72, 55, "dTdT+ttD", "tDDTddd"),
    (24, 15, "tddTdT+ttDDT", "tddddTT-tDtD"),
    (72, 23, "ddTdT+ttDDTdTd", "tDDTddddddTT-t"),
    (216, 47, "ddTTddT+ttt", "tDDTdddddd"),
    (216, 119, "ddTTdT+ttD", "tDDTddddT"),
    (216, 191, "TdTdT+ttD", "tDDTTddd"),
    (216, 71, "tddT+tttDDTdTTdTddT", "tddddTddTddTT-tDtDD"),
    (216, 143, "TddTdT+ttDDTdTd", "tDDTTddddddTT-t"),
    (216, 215, "tddT+tttDDTdTTdTdd", "tddTdddddTTT-tDDtt"),
]


def path(a,b,word):
    paid = []
    for op in word:
        if op == 'd':
            a,b = 2*a,2*b
        elif op == 'D':
            assert not a%2 and not b%2
            a,b = a//2,b//2
        elif op == 't':
            assert not a%2 and b%2
            a,b = 3*a//2,(3*b+1)//2
        elif op == 'T':
            assert not a%3 and b%3 == 2
            a,b = 2*a//3,(2*b-1)//3
            assert not a%2 and b%2
        else:
            assert op in '+-'
            if op == '-':
                assert not a%3 and not b%3
                a,b = a//3,b//3
            assert not a%4 and b%4 == 1
            paid.append((a,b))
            if op == '+':
                a,b = 3*a,3*b
        assert a>0 and b>0
    return (a,b),paid


def check_paths():
    seen = []
    for a,b,left,right in ROWS:
        assert a%4 == 0 and b%4 == 3 and 0 < b < a and not 216%a
        seen.extend(range(b,216,a))
        assert '-' not in left and '+' not in right
        x,u = path(a,b,left)
        y,v = path(3*a,3*b,right)
        assert x == y and 1 <= len(u)+len(v) <= 3
        print(a,b,u+v)
    assert sorted(seen) == list(range(3,216,4))
    print('12 directed path identities cover all 54 classes modulo 216.')


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def traverse(x,t):
    for _ in range(t):
        x = step(x)
    return x


def split(x):
    k = ((x+1)&-(x+1)).bit_length()-1
    s = (x+1)>>k
    return k,s,3**k*s%4


def check_runs():
    for x in range(3,1<<17,4):
        k,s,d = split(x)
        h = traverse(x,k)
        assert h == 3**k*s-1
        if d == 1:
            assert traverse((x-1)//2,k+1) == h//4
        else:
            assert traverse(2*x+1,k+3) == traverse(h,2)
            if x%3 == 2:
                assert step((2*x-1)//3) == x
            else:
                n = x//3 if not x%3 else (2*x+1)//3
                assert n%4 == 1 and n<x and 3*n in (x,2*x+1)
        if x%36 == 31:
            assert traverse((8*x-5)//9,2) == 2*x
        if x%36 == 7:
            assert step((4*x-1)//3) == 2*x
        if x%36 == 19:
            assert step((8*x+1)//3) == 4*x+1
            assert traverse(4*x+1,3) == step(x)
    print('32768 odd-run cases and conditional predecessor identities checked.')


def candidates(r):
    # Build the low bits of n, retaining 9*3**K_t >= 2**t.
    states = [(0,0,1)]
    for t in range(r):
        new = []
        for z,u,p in states:
            for bit in (0,1):
                z1 = z+(bit<<t)
                y = u+3*p*bit
                p1 = p*(3 if y%2 else 1)
                if 9*p1 >= 1<<(t+1):
                    new.append((z1,step(y),p1))
        states = new
    return [(1<<r)+z for z,_,_ in states if z%4==1]


def check_candidates():
    for r in (6,9,12,15,18):
        size = 1<<r
        expected = set()
        live = set()
        for n in range(size+1,2*size,4):
            y,p,possible,high = 3*n,1,True,True
            for t in range(1,r+1):
                p *= 3 if y%2 else 1
                y = step(y)
                possible &= 9*p >= (1<<t)
                high &= 2*y >= 3*n-1
            if possible:
                expected.add(n)
            if high:
                live.add(n)
        got = candidates(r)
        assert len(got) == len(expected) and live <= expected == set(got)
        print(r,'bits,',len(got),'prefixes and',len(live),'height survivors.')


if __name__ == '__main__':
    assert __debug__
    check_paths()
    check_runs()
    check_candidates()
