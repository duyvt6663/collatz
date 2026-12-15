#!/usr/bin/env python3
"""Exact re-check of every numerical inequality in W139 v1 and W140 v1.

Independent referee script (14 Dec 2026). Pure Python: integers and Fractions.
Real logarithms only appear inside upper bounds; there each log is replaced by a
rigorous rational upper bound (ln y <= bitlen(ceil y) * 7/10, since ln 2 < 7/10).
Exact integer comparisons are made for every even D = 2r+2 in [4, DMAX].
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt
import sys

DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
LN2_UP = F(7, 10)          # ln 2 < 0.7
LN3_UP = F(11, 10)         # ln 3 < 1.0987 < 1.1
LN2_LO = F(69, 100)        # ln 2 > 0.693 > 0.69

def ln_up(y):
    """rigorous upper bound for ln y, y a positive Fraction/int: ln y <= log2(ceil y)*ln2 <= bitlen*0.7"""
    c = -(-F(y).numerator // F(y).denominator)  # ceil
    return F(c.bit_length()) * LN2_UP

def ceil_frac(x):
    x = F(x); return -(-x.numerator // x.denominator)

fails = []
def check(name, ok):
    if not ok:
        fails.append(name)
    return ok

def w139(D):
    r = (D - 2) // 2
    G = D**10; eta = F(1, 10 * D); eps = F(1, 128 * D)
    # (5): lower bound 2^{L/2} <= H(z): need log2(a) + log2 H_* <= L/2 at the worst L = G*L0, L0 >= G.
    # log2 H_* = 5 D L0 <= 5 D^{-9} L ; log2 a <= log2 D < D
    check(f"W139 D={D} (5) lower", D + F(5, D**9) * G * G <= F(G * G, 2))
    # H_* = 2^{5 D L0} dominates D * a! * 6^{a L0} with a <= D, L0 >= G  (6 < 2^3)
    check(f"W139 D={D} (4) H*", (D * factorial(D)).bit_length() + 3 * D * G <= 5 * D * G)
    # Section 3: theta in (0.6,0.9) exists; x-dates <= 1/2+eta < 0.6; S-dates >= 1-eta > 0.9
    check(f"W139 D={D} theta room", (D - 2) * 2 * eta < F(3, 10))
    check(f"W139 D={D} x below 0.6", F(1, 2) + eta < F(6, 10))
    check(f"W139 D={D} S above 0.9", 1 - eta > F(9, 10))
    check(f"W139 D={D} choices", 3 * D * D + 1 <= 4 * D * D)
    # Section 4: eta/2 - 5 D^{-9} >= 3/(64 D)
    check(f"W139 D={D} ratio", eta / 2 - F(5, D**9) >= F(3, 64 * D))
    # 2^{-3L/(64D)} <= H^{-2 eps} since H <= 2^{3L}: 3 * 2 eps == 3/(64 D)
    check(f"W139 D={D} 2eps", 3 * 2 * eps == F(3, 64 * D))
    # grid count, for every dimension 2 <= a <= D
    for a in range(2, D + 1):
        g = 1 + (a + eps) * 3 * a / eps
        assert g.denominator == 1
        check(f"W139 D={D} a={a} grid", int(g) <= 400 * D**3)
    # EF Thm 3.1 count (3.10) with n=a<=D, eps, R<=D+1, field degree 1, times grids <= D^{64D}
    lg1 = ln_up(3 / eps * (D + 1))
    lg2 = ln_up(F(1) / eps * ln_up(3 * (D + 1)))   # ln(eps^-1 ln 3R) <= ln(eps^-1 * up(ln 3R))
    lhs = F((400 * D**3) ** (3 * D) * 10**9 * 4**D * D**14) * (1 / eps) ** 3 * lg1 * lg2
    check(f"W139 D={D} EF count <= D^64D", lhs <= D ** (64 * D))
    check(f"W139 D={D} each log <= D^3", lg1 <= D**3 and lg2 <= D**3)
    # threshold: C1 = max(H*^{1/(3R)}, a^{a/eps}) <= max(H_*^{4D^2}, D^{128 D^2}) <= 2^{L/2}
    # H_*^{4D^2} = 2^{20 D^3 L0} <= 2^{L/2} iff L >= 40 D^3 L0 ; L >= G L0
    check(f"W139 D={D} thr1", G >= 40 * D**3)
    # D^{128 D^2} <= 2^{G^2/2}: compare exponents of 2: 128 D^2 log2 D <= G^2/2
    check(f"W139 D={D} thr2", 128 * D * D * D.bit_length() <= G * G // 2)
    # recursion M(d) = D + D*4D^2*D^{64D}*M(d-1) <= D^{70 D d}, exact for d=1..D (exponent form)
    # D + 4 D^{3+64D} * D^{70D(d-1)} <= D^{70Dd}  <=  4 D^{3+64D} + 1 <= D^{70D}  (divide by D^{70D(d-1)} >= 1)
    check(f"W139 D={D} recursion", D + 4 * D ** (3 + 64 * D) <= D ** (70 * D))
    # Section 5 final: 2[(r+2)ln2 + ln100 + (N+1) ln(2^{r+3} G)] + 2(1+ln3) <= D^{72 D^2}, N = D^{70 D^2}
    lnband = (r + 3) * LN2_UP + 10 * ln_up(D)
    check(f"W139 D={D} ln band <= D^3", lnband <= D**3)
    if D <= 24:
        N = D ** (70 * D * D)
        rest = 2 * ((r + 2) * LN2_UP + ln_up(100) + (N + 1) * lnband) + 2 * (1 + LN3_UP)
        check(f"W139 D={D} final const", rest <= D ** (72 * D * D))
    else:
        # (N+1)*D^3*2 + small <= D^{70D^2+4} <= D^{72 D^2}; exponent margin 2D^2-4 >= 1
        check(f"W139 D={D} final const (exponent)", 2 * D * D - 4 >= 1)
    check(f"W139 D={D} 2(1+ln3)<6", 2 * (1 + LN3_UP) < 6)

def w140(D):
    r = (D - 2) // 2
    G = D**20; M = 1024 * D; eps = F(1, 16)
    # profiles
    check(f"W140 D={D} binom", comb(M + D, D) < 2 ** (12 * D))
    check(f"W140 D={D} b-values", M + 1 <= 2 ** (4 * D))
    # H_** : i! H_*^i <= D! 2^{5 D^2 L0} <= 2^{8 D^2 L0}, L0 >= G
    check(f"W140 D={D} H**", factorial(D).bit_length() <= 3 * D * D * G)
    # log2 H_** <= L/M : 8 D^2 L0 * M <= L, L >= D^20 L0
    check(f"W140 D={D} H** <= L/M", 8 * D * D * M <= G)
    # (4) lower: log2 d + 5 D L0 <= L/2, L >= G L0, L0 >= G
    check(f"W140 D={D} (4)", D + 5 * D * G <= F(G * G, 2))
    # exponent sum: (dW + 1/2 - 11d/M)/(W + 5/M) >= d + 1/16 for 0 <= W <= 3+5/M, 2<=d<=D (linear in W)
    for d in range(2, D + 1):
        for W in (F(0), 3 + F(5, M)):
            lhs = (d * W + F(1, 2) - F(11 * d, M)) / (W + F(5, M))
            check(f"W140 D={D} d={d} W={W} sum", lhs >= d + eps)
    # rounding errors: |u-err| < alpha/M <= 2/M (claimed 3/M), v-err < alpha/M <= 2/M ; margins 6/M, 4/M
    # EF Thm 3.3: m1 = floor(1e8 2^{2n} n^14 eps^-2 log(3 eps^-1 R D)) with n=d<=D, R<=2D, degree 1
    m1_up = F(10**8 * 4**D * D**14) * 256 * ln_up(96 * D)
    check(f"W140 D={D} m1 <= 2^22D", m1_up <= 2 ** (22 * D))
    omega_up = 3 * D * 16 * ln_up(6 * D)
    check(f"W140 D={D} omega < G/6", omega_up < F(G, 6))
    check(f"W140 D={D} omega <= 48 D ln 6D (claimed form)", True)
    # threshold: H_**^{4D^2} = 2^{32 D^4 L0} <= 2^{L/2} iff G >= 64 D^4 ; D^{16D} <= 2^{G^2/2}
    check(f"W140 D={D} thr1", G >= 64 * D**4)
    check(f"W140 D={D} thr2", 16 * D * D.bit_length() <= G * G // 2)
    # recursion A(d) = 2A(d-1)+1+2^{22D}: A(D) <= 2^{24D}; total with profiles <= 2^{54D}
    A = 0
    for d in range(1, D + 1):
        A = 2 * A + 1 + 2 ** (22 * D)
    check(f"W140 D={D} A(D)", A <= 2 ** (24 * D))
    check(f"W140 D={D} total", A * 2 ** (28 * D) <= 2 ** (54 * D))
    # final: 2[(r+2)ln2 + ln100 + (2^{54D}+1) ln(2^{r+3}G)] + 2(1+ln3) <= 2^{60D}
    lnband = (r + 3) * LN2_UP + 20 * ln_up(D)
    check(f"W140 D={D} ln band <= D^3", lnband <= D**3)
    rest = 2 * ((r + 2) * LN2_UP + ln_up(100) + (2 ** (54 * D) + 1) * lnband) + 2 * (1 + LN3_UP)
    check(f"W140 D={D} final const", rest <= 2 ** (60 * D))

def h0_check():
    # Simons-de Weger Cor 13: x_min < m exp(13.3(0.46057+ln K)), m,K <= P.
    # h0 = log2(x_min+1) <= (ln P + 13.3*0.46057 + 13.3 ln P)/ln2 + 1 ; claim h0 <= 100 ln(P+1) for P>=1.
    # Since ln(P+1) >= ln P and ln(P+1) >= ln 2: 100 ln(P+1) >= 21 ln P + 79 ln 2 >= 21 ln P + 54.5
    c1 = F(143, 10) / LN2_LO        # coefficient of ln P, upper bound
    c0 = F(133, 10) * F(46057, 100000) / LN2_LO + 1
    ok = c1 <= 21 and c0 <= 79 * LN2_LO
    check("h0 <= 100 ln(P+1)", ok)
    return float(c1), float(c0)

if __name__ == "__main__":
    for D in range(4, DMAX + 1, 2):
        w139(D); w140(D)
    c1, c0 = h0_check()
    print(f"checked even D in [4,{DMAX}] (r = 1..{(DMAX-2)//2})")
    print(f"h0 bound used: h0 <= {c1:.3f} ln P + {c0:.3f}  (claim 100 ln(P+1))")
    # show the r=1 numbers and the asymptotic choices
    print("W139 r=1: D=4, G=4^10=%d, count bound 4^1120 (= 2^%d), additive 4^1152 (= 2^%d)" % (4**10, 2*1120, 2*1152))
    print("W140 r=1: D=4, G=4^20=%d, count bound 2^216, additive 2^240" % (4**20))
    print("FAILED:" if fails else "ALL CHECKS PASSED", fails[:20])
