# Independent replay of the W62/W64 witness: digit lifting instead of the modular
# window solver, carries from orbit values, crossing times from the exact alpha formula.
import sys, math
from fractions import Fraction
sys.set_int_max_str_digits(0)
sys.path.insert(0, '.')
from own1_carries import lift, orbit, first_carry
mask = int(open(sys.argv[1]).read(), 16)
e = []
for i in range(2048): e += [1, 0, (mask >> i) & 1, 0]
assert not any(a & b for a, b in zip(e, e[1:]))
R, h, V = lift(e)
print('letters', len(e), 'R bit length', R.bit_length(), 'R < 8^8154:', R < 8**8154)
# crossings of the actual integer orbit
o = orbit(R, e)
cross = {d: next(i for i, x in enumerate(o) if x >= 8**d) for d in (8154, 8155, 8156)}
print('first crossing steps', cross, 'gaps', cross[8155] - cross[8154], cross[8156] - cross[8155])
print('remainder of orbit after 8192 letters mod 8:', o[-1] % 8)
# least starts stay constant through the run, i.e. R_{d} for d in [8154, 8192]
print('R_d constant for d=8154..8192:', all(R % 8**d == R for d in range(8154, 8193)), ' R_8153 == R:', R % 8**8153 == R)
# append the forced A
e2 = e + [1]
R2, h2, _ = lift(e2)
print('R_8193 - R_8192 == 2*8^8192:', R2 - R == 2 * 8**8192)
W = orbit(R, e)[:60]; W2 = orbit(R2, e2)[:60]
print('first carries, 8192 letters, widths 8154..8157:', [first_carry(W, e, d) for d in range(8154, 8158)])
print('first carries, 8193 letters, widths 8154..8157:', [first_carry(W2, e2, d) for d in range(8154, 8158)])
# alpha formula: alpha = z - E_0 with digits after the prefix set to zero
n = len(e)
num = sum(b * 8**i * 9**(n - 1 - i) for i, b in enumerate(e))   # 9^n * E_0
A = R * 9**n - num                                               # alpha = A / 9^n
ok = all(-(-A * 9**i // (9**n * 8**i)) == o[i] for i in range(60))
print('v_i == ceil(alpha*lambda^i) for i<60:', ok)
lam = math.log(9 / 8)
for d in (8154, 8155, 8156):
    x = (math.log(8**d - 1) - (math.log(A) - n * math.log(9))) / lam
    print('d', d, 'log_lambda((8^d-1)/alpha) = %.6f' % x, 'predicted T', math.floor(x) + 1, 'actual', cross[d])
