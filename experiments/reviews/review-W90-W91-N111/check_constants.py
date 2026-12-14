"""Independent check of the W90 constants (not using horizon.py or bounds.py).
Decimal logarithms at 80 digits; Farey neighbours found by brute force; the
phase maximum W(81,0) evaluated from its definition on a dense grid plus all
breakpoints; the spacing bound enumerated over m = 1..200000."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 80
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
alpha = ln2/ln3
B = 2075 * 2**60
P, Q = 114208327604, 72057431991
R0, S = 103768467013, 65470613321
N, A = P+R0, Q+S
theta = Dm('0.5488')
U = 2**81
assert N*S - A*R0 == 1 and P*S - Q*R0 == 1
z = Dm(B)*(N*ln2 - A*ln3)
g = Dm(B)*(S*ln3 - R0*ln2)
print('z =', round(z, 4), ' 4z =', round(4*z, 4))
print('g =', round(g, 4))
print('log(U/B) =', round((Dm(U)/B).ln(), 6))

def farey(K):
    # largest fraction below alpha and smallest above, denominators <= K
    lo = max(((int(qq*alpha), qq) for qq in range(1, K+1)), key=lambda t: Dm(t[0])/t[1])
    hi = min(((int(bb*alpha)+1, bb) for bb in range(1, K+1)), key=lambda t: Dm(t[0])/t[1])
    return lo, hi

def expsum_pos(p, q):
    # sum_{j>=0} 3^floor(jp/q)/2^j
    per = sum((Dm(3)**((p*j)//q))/(Dm(2)**j) for j in range(1, q+1))
    ratio = Dm(3)**p/Dm(2)**q
    return 1 + per/(1-ratio)

def expsum_neg(a, b):
    # sum_{k>=1} 2^k / 3^ceil(k a / b)
    per = sum((Dm(2)**k)/(Dm(3)**(-((-k*a)//b))) for k in range(1, b+1))
    ratio = Dm(2)**b/Dm(3)**a
    return per/(1-ratio)

# phase maximum W(81,0) from the definition: max over v in [1,3)
import math
d81 = 1 - Dm(81)/(3*B)
def Rmod(logt):  # log3 of R(t) in [0,1)
    return logt - math.floor(logt)
lg3_2 = math.log(2)/math.log(3)
def Wsum(lv):  # lv = log_3 v in [0,1)
    return sum(3**(-Rmod(lv - j*lg3_2)) for j in range(81))
cands = [i/200000 for i in range(200000)]
cands += [Rmod(1 - Rmod(-i*lg3_2)) for i in range(81)]  # v = 3/q_i
best = max(Wsum(c) for c in cands)
print('W(81,0) max (float, grid+breakpoints) =', best/float(d81))
high_blocks = N//81 + 1

for K in [83, 484, 1053, 24726]:
    (p, q), (a, b) = farey(K)
    assert a*q - p*b == 1 and q <= K and b <= K < q+b
    dp = q*ln2 - p*ln3; dm = a*ln3 - b*ln2
    eps = Dm(K)/(3*B)
    # brute force: the smallest |h ln2 - e ln3| over 0<h<=K equals min(dp, dm)
    mn = min(min(abs(h*ln2 - e*ln3) for e in (int(h*alpha), int(h*alpha)+1)) for h in range(1, K+1))
    assert abs(mn - min(dp, dm)) < Dm(10)**-60, (K, mn, dp, dm)
    right = int(q/(dp-eps)) + 1; left = int(b/(dm-eps)) + 1
    Cw = int((1+Dm(10)**-10)*(expsum_pos(p, q) + expsum_neg(a, b))) + 1
    def count(V):
        hi = high_blocks*50*Dm(B)/V
        x = (4*z - hi - left - right)/Cw
        return max(0, math.floor(x) + 1) if x > 0 else 0  # M > x; no bound when x <= 0
    Dd = 7*left + K
    bracket1 = g + z - theta*Q/3
    gap_m1 = bracket1 - (theta*Dd + 220)/3
    gap_kpos = g - (theta*Dd + 220)/3
    # enumerate m >= 2 exactly with t' = floor(m R0/N)+1 and b' = t'A - mS
    worst = None
    for mm in range(2, 200001):
        t = (mm*R0)//N + 1
        bnd = mm*(g + theta*S/3) + t*(z - theta*A/3) - (theta*Dd + 220)/3
        worst = bnd if worst is None or bnd < worst else worst
    print(f'K={K}: p/q={p}/{q} a/b={a}/{b} d+={float(dp):.6e} d-={float(dm):.6e} '
          f'R={right} L={left} C={Cw} count={count(Dm(U))} narrow={count(16*Dm(B))} '
          f'D={Dd} gap(m=1)={float(gap_m1):.1f} gap(k>0)={float(gap_kpos):.4e} min gap(2<=m<=2e5)={float(worst):.4e}')
print('bracket m=1 minus 220/3 =', float(g + z - theta*Q/3 - Dm(220)/3))
print('bracket f      =', float(2*g + z - theta*(Q-S)/3))
print('z < theta*A/3 :', z < theta*A/3)
print('13822*1054 =', 13822*1054)
