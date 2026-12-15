# Independent finite test of W217 section 2 ("separation" and the concentration estimate (1)).
# For a family V(d), d = 1..2^(r+1), follow T from V(d). At every eligible running minimum i of
# S_i = alpha*a_i - i (with V_h >= 2^(b-1) for h <= i), the next L parities are the residue V_i mod 2^L.
# Separation claims: for large b no two parameters share (family, i, a_i, V_i mod 2^L) once L >= (1+eta) r.
# Here b = 32, r = 16, so the test is finite and can only show the trend, not the asymptotic claim.
import math, random, sys
from collections import defaultdict
alpha = math.log2(3); g = 1 - alpha/2
def T(x): return (3*x+1)//2 if x % 2 else x//2

b = 32; rho = 0.5; r = int(rho*b); m = b - r
Ls = [r-4, r, r+2, r+4, r+6, r+8, r+12]
QMAX = int(4*b)

def run(name, Vfun, ds):
    keys = {L: defaultdict(set) for L in Ls}
    dev = []
    for d in ds:
        V = Vfun(d)
        if V is None or V < 2**(b-1): continue
        a = 0; S = 0.0; Smin = 0.0; worst = 0.0
        x = V
        for i in range(QMAX+1):
            if x < 2**(b-1): break
            if S <= Smin + 1e-12:          # running minimum (including i = 0)
                Smin = S
                for L in Ls:
                    keys[L][(i, a, x % (1 << L))].add(d)
            worst = max(worst, abs(S + g*i))
            if x % 2: a += 1
            x = T(x); S = alpha*a - (i+1)
        dev.append(worst/b)
    out = []
    for L in Ls:
        coll = sum(len(v)*(len(v)-1)//2 for v in keys[L].values() if len(v) > 1)
        out.append("L=r%+d:%d" % (L-r, coll))
    dev.sort(); n = len(dev)
    print("%-44s n=%6d colliding pairs: %s" % (name, n, " ".join(out)))
    print("%-44s max_q |S_q+gq|/b over the run above 2^(b-1): median %.3f, 99%% %.3f, max %.3f" %
          ("", dev[n//2], dev[int(0.99*n)], dev[-1]))
    sys.stdout.flush()

ds = range(1, 2**(r+1)+1)
print("b=%d rho=%.2f r=%d m=%d; %d parameters per family" % (b, rho, r, m, len(ds)))
# original family (W217 section 3): V = 3^m d - 1
run("original V=3^m d-1", lambda d: 3**m*d - 1, ds)
# k >= m case: dyadic denominator, V = floor(3^D d / 2^t) + offset, with 3^D/2^(m+t) in [2/3, 8/7]
for (D, t, off) in ((13, 5, 0), (13, 5, 7), (19, 14, -3)):
    k = m + t
    assert 2/3 <= 3**D/2**k <= 8/7, (D, k, 3**D/2**k)
    run("k>=m: V=floor(3^%d d/2^%d)%+d" % (D, t, off), lambda d, D=D, t=t, off=off: (3**D*d >> t) + off, ds)
# k < m case: V = 3^(D+a_p) d + T^p(h)   (h = -1: a_p = p, T^p(h) = -1;  h = 3, p = 6: a_p = 3, T^6(3) = 2)
def Tp(h, p):
    a = 0
    for _ in range(p):
        if h % 2: a += 1
        h = T(h)
    return a, h
for (D, p, h) in ((7, 5, -1), (6, 6, 3), (8, 3, 5)):
    k = m - p
    assert 2/3 <= 3**D/2**k <= 8/7, (D, k)
    ap, c = Tp(h, p)
    run("k<m: h=%d p=%d -> V=3^%d d%+d" % (h, p, D+ap, c), lambda d, A=D+ap, c=c: 3**A*d + c, ds)
# shuffled control: random starts of the same size (no affine structure in d)
random.seed(7)
rnd = {d: random.randrange(3**m, 3**m*2**(r+1)) for d in ds}
run("control: random V of the same size", lambda d: rnd[d], ds)
