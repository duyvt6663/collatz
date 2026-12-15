# Referee's independent check of N240 section 1 (no Farey argument).
# (a) maxr[j] = largest r with 3^r < 2^j, by exact integer comparison, for j <= 4096 (table for n240_direct.c).
# (b) The bound x <= r/(3(j ln2 - r ln3)) maximised directly over every j <= 301,993 with
#     50-digit Decimal logarithms; r = largest with 3^r < 2^j maximises it for each j.
# (c) The sharper elementary bound x <= r 2^j / (3(2^j - 3^r)) maximised over j <= 480.
import sys
from decimal import Decimal, getcontext
getcontext().prec = 60
out = sys.argv[1]
r = 0; rows = [0]
for j in range(1, 4097):
    while 3**(r+1) < 2**j: r += 1
    assert 3**r < 2**j <= 3**(r+1) or 3**(r+1) > 2**j
    rows.append(r)
open(out,'w').write('\n'.join(map(str,rows))+'\n')
L2, L3 = Decimal(2).ln(), Decimal(3).ln()
best = (Decimal(0), 0, 0)
r = 0
for j in range(1, 301994):
    while (r+1)*L3 < j*L2: r += 1
    b = Decimal(r)/(3*(j*L2 - r*L3))
    if b > best[0]: best = (b, j, r)
print('max over j<=301993 of r/(3(j ln2 - r ln3)) =', best[0], 'at j =', best[1], 'r =', best[2])
assert int(best[0]) == 7216102492
M = 0; arg = None; r = 0
for j in range(1, 481):
    while 3**(r+1) < 2**j: r += 1
    v = r*2**j // (3*(2**j - 3**r))
    if v > M: M, arg = v, (j, r)
print('max over j<=480 of floor(r 2^j/(3(2^j-3^r))) =', M, 'at (j,r) =', arg)
