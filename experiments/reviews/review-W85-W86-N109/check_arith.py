"""Referee: independent high-precision check of the W85 numbers (Decimal ln, 80 digits; no series from horizon.py)."""
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr
getcontext().prec = 80
L2, L3 = Dm(2).ln(), Dm(3).ln()
lg = L3 / L2
B = 2075 * 2**60
th = Dm(5488) / Dm(10000)
P, Q = 114208327604, 72057431991
R, S = 103768467013, 65470613321
print("P*S-Q*R =", P*S - Q*R)
print("R/S < log2(3) < P/Q:", Dm(R)/Dm(S) < lg < Dm(P)/Dm(Q))
print("P+R =", P+R, " Q+S =", Q+S)
# identity n = P(Sn-Ra) + R(Pa-Qn) symbolically on random integers
import random
for _ in range(1000):
    n, a = random.randrange(1, 10**15), random.randrange(1, 10**15)
    assert n == P*(S*n - R*a) + R*(P*a - Q*n) and a == Q*(S*n - R*a) + S*(P*a - Q*n)
print("identity n=P(Sn-Ra)+R(Pa-Qn) holds on 1000 random pairs")
z = P*L2 - Q*L3
print("3B(P log2 - Q log3)/Q (normalized ceiling) =", +(3*B*z/Q))
print("margin 3B(P log2-Q log3) - theta Q - 220 =", +(3*B*z - th*Q - 220))
print("allowed mean theta+220/Q =", +(th + Dm(220)/Q))
print("3B log2 / Q =", +(3*B*L2/Q))
n, a = P+R, Q+S
print("mean needed at next pair (P+R,Q+S) =", +((3*B*(n*L2 - a*L3) - 220)/a), " ratio 0.5488/that =", +(th/((3*B*(n*L2 - a*L3) - 220)/a)))
print("(P+R)/(Q+S) > log2 3:", Dm(n)/Dm(a) > lg)
# continued fraction of log2 3 and its convergents / semiconvergents
x = lg; cf = []
for _ in range(25):
    q = int(x); cf.append(q); x = 1/(x - q)
print("cf(log2 3) =", cf)
h0, h1, k0, k1 = 0, 1, 1, 0
conv = []
for q in cf:
    h0, h1 = h1, q*h1 + h0
    k0, k1 = k1, q*k1 + k0
    conv.append((h1, k1))
print("convergents containing P/Q or R/S:", [c for c in conv if c in [(P,Q),(R,S),(P+R,Q+S)]])
# Trivial horizon with no search: theta=1, no boundary.  Smallest n>0 with some a, 3^a<2^n and 3B(n L2-a L3) < a.
# Using Farey neighbours: walk upper approximants of log2 3 in increasing n.
def failing(n, a, theta, bnd):
    return Dm(n)/Dm(a) > lg and 3*B*(n*L2 - a*L3) < theta*a + bnd
# upper approximants (best from above) are of the form semiconvergents; enumerate via Stern-Brocot descent
lo_, hi_ = (1, 1), (2, 1)   # 1 < log2 3 < 2 as fractions n/a
found = {}
for _ in range(200):
    med = (lo_[0]+hi_[0], lo_[1]+hi_[1])
    for name, th_, bd in [("trivial theta=1,boundary 0", Dm(1), 0), ("W85 theta=0.5488,boundary 220", th, 220)]:
        if name not in found and failing(med[0], med[1], th_, bd):
            found[name] = med
    if Dm(med[0])/Dm(med[1]) > lg: hi_ = med
    else: lo_ = med
    if len(found) == 2: break
print("first failing upper approximant (smallest n):", found)
# cycle corollary arithmetic: any cycle has 3^a<2^n; so cycle length >= P+R under the W85 statement.
# mirror 3x-1 cycles: (n,a) for cycles through 1, 5, 17
def mirror_cycle(x0):
    x, n, a = x0, 0, 0
    while True:
        if x % 2: x = (3*x - 1)//2; a += 1
        else: x //= 2
        n += 1
        if x == x0: return n, a
for c in [1, 5, 17]:
    n_, a_ = mirror_cycle(c)
    print("mirror cycle through", c, ": n =", n_, "a =", a_, " 3^a > 2^n:", 3**a_ > 2**n_)
