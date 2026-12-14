"""Referee: independent check of W89 (Decimal logs, 70 digits).  Recomputes g, z, the two brackets, the r = 10^7
tests and the diameter bound; then enumerates the lattice decomposition (h,b) = k(R,S) + t(n,a) for every
k = -m, 1 <= m <= 200000 and k = 1..2000, checking 0 < h < n, the formula for t, t <= u+v, and that the exact
lower bound on the contraction exceeds g for every m >= 2."""
from decimal import Decimal as Dc, getcontext
getcontext().prec = 70
ln2, ln3 = Dc(2).ln(), Dc(3).ln()
B = 2075 << 60
P, Q, R, S = 114208327604, 72057431991, 103768467013, 65470613321
n, a = P + R, Q + S
th = Dc("0.5488")
assert n*S - a*R == 1 and 2*R < n
g = B*(S*ln3 - R*ln2); z = B*(n*ln2 - a*ln3)
print("g =", +g); print("z =", +z, " theta*a/3 =", +(th*a/3))
print("bracket u: 2g+z-theta(Q-S)/3 =", +(2*g + z - th*(Q - S)/3))
print("bracket v: g+z-theta Q/3 =", +(g + z - th*Q/3))
r = Dc(10)**7
print("D > g - r =", +(g - r))
print("whole-path mean of B/u > 3(g+z-r)/a =", +(3*(g + z - r)/a))
print("billion-window mean > ", +((3*(g + z - r) - th*(Q - 10**9) - 440)/10**9), " -> some state below B/that =", +(1/((3*(g + z - r) - th*(Q - 10**9) - 440)/10**9)), "B")
print("diameter bound (D <= 1.105e10):", +((3*(Dc(11050000000) - 2*g - z + 2*r) + th*Q + 220)/th))
# lattice enumeration
worst = None; bad = 0
for m in range(1, 200001):
    t = (m*R)//n + 1
    h, b = -m*R + t*n, -m*S + t*a
    if not (0 < h < n): bad += 1; continue
    if n*b - a*h != -m: bad += 1
    u, v = divmod(m, 2)
    if t > u + v: bad += 1
    low = m*g + t*z - (th*b + 220)/3
    if m >= 2 and (worst is None or low < worst[0]): worst = (low, m, h, b)
    if m == 1: print("m=1: (h,b) =", (h, b), "== (P,Q):", (h, b) == (P, Q), " lower bound", +low)
for k in range(1, 2001):
    # t <= 0 forced; check that only t <= 0 gives 0<h<n
    ts = [t for t in range(-3, 3) if 0 < k*R + (t - (k*R)//n)*n < n]
    for t0 in ts:
        tt = t0 - (k*R)//n
        if tt > 0: bad += 1
print("lattice violations:", bad, " min lower bound over 2<=m<=200000: %.6e at m=%d" % (worst[0], worst[1]), " > g:", worst[0] > g)
