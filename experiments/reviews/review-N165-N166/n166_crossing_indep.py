# Independent recomputation of N166's charges (my own organisation of the same bound):
# probability mass (not list counts) is propagated, lengths are capped only at L_N,
# deadlines are computed as floor(tau) from a 60-digit log2(3), and the depth-24 weight
# W_24 is evaluated with the exact exponent tau_24 - t instead of the 5/4 rounding.
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 60
AL = Decimal(3).ln() / Decimal(2).ln()
tau = lambda d: Decimal(34) + AL * (d - 22)
H = {39: 2, 40: 4, 41: 7, 42: 10, 43: 17, 44: 35, 45: 67, 46: 124, 47: 209, 48: 336, 49: 586, 50: 1017,
     51: 1752, 52: 3076, 53: 5197, 54: 8716, 55: 14520, 56: 23997, 57: 39218, 58: 63805, 59: 102639}
L = lambda i: int(tau(24 + i))          # floor, tau is never an integer for i >= 1
assert all(L(i) == 33 + (3 ** (i + 2)).bit_length() for i in range(1, 400))
def first_crossing(N):
    mass = {t: F(n) for t, n in H.items()}     # depth 24 lists, probability 1 each (fixed digits)
    cost = F(0); LN = L(N)
    for i in range(1, N + 1):
        Li = L(i); new = {}
        for t, m in mass.items():
            for z in range(t + 1, LN + 1):
                w = m / 3                      # one more gap costs one ternary digit
                if z <= Li: cost += w
                else: new[z] = new.get(z, 0) + w
        mass = new
    return cost
c180 = first_crossing(180)
print('first-crossing charge, N=180:', float(c180), ' (author 0.208118)')
W24_exact = sum(n * Decimal(3) ** (tau(24) - t) for t, n in H.items())
print('W_24 front, exact exponent:', W24_exact, ' (author bound 0.7023 via 5/4 rounding)')
tail = F(25, 4) * 3 * F(2, 3) ** 23
rest = F(4, 5) * F(24, 25) ** 180
tot = c180 + tail + rest
print('total failure bound:', float(tot), ' success bound:', float(1 - tot), ' > 0.789:', 1 - tot > F(789, 1000))
print('3^alpha/6 =', Decimal(3) ** AL / 6, '< 24/25')
