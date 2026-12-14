# Stress the W63 run bound with frequencies h = 9^K that create long runs of small phases.
import sys, math
from fractions import Fraction
sys.path.insert(0, '.')
from own4_fourier import theta, rho, eta
worst = 0; viol = 0; longest = 0
for n in (120, 240):
    for K in range(1, n, 7):
        h = 9**K
        free = [i for i in range(n) if i % 4 == 2]
        th = {i: theta(h, i, n) for i in free}
        run = 0; prev = None
        for i in free:
            if th[i] != 0 and abs(th[i]) < eta:
                run = run + 1 if prev == i - 4 else 1; prev = i
                longest = max(longest, run)
                bound = 1 + rho * (n - i) / 4
                worst = max(worst, run / bound)
                if run > bound: viol += 1
            # integer relation always
            if i + 4 < n: assert (9**4 * th[i + 4] - 8**4 * th[i]).denominator == 1
        b = sum(1 for i in free if th[i] != 0 and abs(th[i]) >= eta)
        if K % 35 == 1: print('n', n, 'h=9^%d' % K, 'nonsmall', b, 'of', len(free), 'guarantee ~%.1f' % (math.log(1 + n) / math.log(1 + rho)))
print('longest small run', longest, 'max run/bound %.3f' % worst, 'violations', viol)
