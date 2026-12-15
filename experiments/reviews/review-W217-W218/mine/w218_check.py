# Independent checks of W218 sections 1-3.
import random
from fractions import Fraction
tight = 0.0
def T(x): return (3*x+1)//2 if x % 2 else x//2
def it(x, k):
    for _ in range(k): x = T(x)
    return x
def word(x, k):
    s = ''
    for _ in range(k): s += str(x % 2); x = T(x)
    return s

# --- Section 1: exhaustive check of the local identity for all v < 2*10**6, all t with 3^t | v+1
cnt = 0
for v in range(3, 2*10**6):
    # a = number of odd steps from v, then need two even steps
    a = 0; y = v
    while y % 2: y = T(y); a += 1
    if a == 0: continue
    if y % 4: continue                       # need two even steps after the run
    z = y // 4
    assert (v+1) % 2**a == 0 and ((v+1) >> a) % 2 == 1
    d = (v+1) >> a
    assert z == (3**a*d-1)//4 and (3**a*d-1) % 4 == 0
    t = 0
    while True:
        if (v+1) % 3**t: break
        num = 2**t*(v+1)
        assert num % (2*3**t) == 0
        u = num//(2*3**t) - 1
        if u >= 1:
            assert it(u, a+1+t) == z, (v, t)
            cnt += 1
        t += 1
print("section 1 identity: checked", cnt, "(v,t) pairs, all pass")

# --- Section 2: the four witnesses, cross-checked against W211's table
rows = [(1126015,54,3127295,11,1,1042431,54),(1394431,202,2557759,6,0,1278879,203),
        (1689023,53,3127295,11,0,1563647,54),(2091647,145,3683791,4,0,1841895,146)]
w211 = {1126015:(67,1042431,13,67625867),1394431:(210,1278879,7,7283621),
        1689023:(66,1563647,12,67625867),2091647:(151,1841895,5,4662299)}
for x,i,v,a,t,u,saved in rows:
    assert it(x,i) == v
    w = word(v, a+2); assert w == '1'*a+'00', w
    assert (v+1) % 3**t == 0
    uu = 2**t*(v+1)//(2*3**t)-1; assert uu == u
    z = it(v, a+2)
    assert it(u, a+1+t) == z
    assert saved == i+1-t
    J,U,S,Z = w211[x]
    assert (J,U,S,Z) == (i+a+2, u, a+1+t, z), (x, (i+a+2,u,a+1+t,z), w211[x])
    # all states of the original path positive-time above the row's competitor bound
    print("row x=%d: v=%d a=%d t=%d u_t=%d u<x:%s  date=%d steps=%d z=%d  saved=%d  nu3(v+1)=%d" %
          (x, v, a, t, u, u < x, i+a+2, a+1+t, z, saved, max(k for k in range(20) if (v+1) % 3**k == 0)))
# 'first needs the additional odd predecessor': u_0 for row 1 exceeds x
print("row1 u_0 =", (3127295-1)//2, "> x=1126015:", (3127295-1)//2 > 1126015)

# --- Section 3: symbolic residue checks
for h in range(1, 2**12, 2):
    if (27*h+1) % 16 == 0:          # 2^3 | (27h+1)/2
        assert h % 16 == 13
for h in range(13, 2**14, 16):
    assert word(4*h-1, 6) == '110010', h
    assert word(2*h-1, 5) == '10110', h
    assert word(h-1, 1) == '0', h
print("section 3 residues: h = 13 mod 16 forced; parities of w1, w2, w3 as claimed for all h = 13 mod 16 below 2^14")

# --- Section 3: random large instances of the family 1110 1^a 00
random.seed(20261214)
worst = 0.0
for b in (40, 60, 100, 200, 400):
    for theta in (0.25, 0.5, 0.75):
        a = int(theta*b); n = a+6
        target = '1110' + '1'*a + '00'
        # build the residue mod 2^n bit by bit (lift one step at a time)
        r = 0
        for k in range(1, n+1):
            if word(r, k) != target[:k]: r += 2**(k-1)
            assert word(r, k) == target[:k]
        for trial in range(20):
            Y = random.randrange(2**b, 2**(b+1))
            lo = -(-9*Y//10)
            # random start in [9Y/10, Y] in the residue class
            q0 = -(-(lo-r)//2**n); q1 = (Y-r)//2**n
            assert q1 >= q0
            x = r + 2**n*random.randrange(q0, q1+1)
            assert word(x, n) == target
            path = [x]
            for _ in range(n): path.append(T(path[-1]))
            assert all(p > Y for p in path[1:])
            v = path[4]; assert v == (27*x+19)//16
            z = path[n]
            u0 = (v-1)//2; assert u0 < x and it(u0, a+1) == z and n-(a+1) == 5
            h = (x+1)//8; assert (x+1) % 8 == 0 and h % 2 == 1 and h % 16 == 13
            assert z*27 >= x*3**n // 2**n
            for l in (1, 2, 3):
                w = 2**(3-l)*h-1; y = w
                for s in range(0, n):
                    if s >= 7-l:
                        # exact rational comparison (floats fail in the 16th digit: the bound is tight)
                        ratio = Fraction(y, z)
                        bound = Fraction(2, 3)**(n-s)*(Fraction(3**(l-1), 2**l) + Fraction(27, x))
                        assert ratio <= bound, (b, theta, l, s)
                        assert ratio <= Fraction(3, 4) + Fraction(18, x)
                        worst = max(worst, float(ratio))
                        tight = max(tight, float(ratio/bound))
                    assert y != z
                    y = T(y)
print("section 3 family: 300 random instances (b up to 400): all states > Y, u_0 saves 5 steps, no shifted start w_l hits z before date n; max T^s(w_l)/z =", worst, "; max ratio/bound =", tight)
