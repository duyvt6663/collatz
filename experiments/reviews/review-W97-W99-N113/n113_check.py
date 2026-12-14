"""Referee: independent recomputation of the N113/W96 counts with 80-digit Decimal logs."""
from decimal import Decimal as D, getcontext
getcontext().prec = 80
B = D(2075 * 2**60); N = 217976794617; A = 137528045312
E = D(N) / (3 * B)
z = B * (N * D(2).ln() - A * D(3).ln())
for name, V in [('27B(1-E)', 27 * B * (1 - E)), ('16B', 16 * B)]:
    need = 4 * z - 50 * (N // 81 + 1) * B / V
    print(name, 'dates below V exceed', need, '-> at least', int(need) + 1)
print('4z =', 4 * z, ' E =', E)
