"""Block inequality (3) of N266 and the gating controls of review-regroup-N174-N243.

For an orbit sample y_0..y_n of y -> y/2, (M y + s)/2 (M = 3 or 5, s = +1 or -1 via |y|):
  h_i = log2(y_i + 1); covered(i) = some interval through i of length >= delta*h_i passes
  the band test (closed factor W) or C-linear factor complexity (C = 2).
  Blocks by N266 sec. 4: from a, end at the first b > a with h_b <= gamma (b - a); restart at b.
  Per block: excess = alpha*U - (f m + h_a), alpha = log2 M, f = alpha - 1, U = covered dates in [a, b).
  (3) says excess <= (4 alpha gamma + xi) m for long blocks, xi -> 0 as m -> infinity.
Reports covered fractions (band only, complexity only, either) and the worst blocks.
"""
import sys, os, math, random, time
sys.path.insert(0, os.path.dirname(__file__))
from common import Band, complexity_best, heights

def run(name, y, M, deltas=(0.25, 0.5), gamma=0.05, C=2, W=3):
    t = time.time()
    n = len(y) - 1
    alpha = math.log2(M); f = alpha - 1
    h = heights(y)
    bb = Band(y, W, 'closed').best_lengths()
    bits = [v % 2 for v in y[:-1]]
    cb = complexity_best(bits, C)
    # blocks
    blocks = []; a = 0
    while a < n:
        b = a + 1
        while b < n and h[b] > gamma * (b - a): b += 1
        blocks.append((a, b)); a = b
    print('== %s: n = %d steps, h_0 = %.1f, max h = %.1f, band W=%d, C=%d, gamma=%.2f, blocks = %d (longest %d)' % (
        name, n, h[0], max(h), W, C, gamma, len(blocks), max(b - a for a, b in blocks)))
    for dl in deltas:
        cov_b = [bb[i] >= dl * h[i] for i in range(n)]
        cov_c = [cb[i] >= dl * h[i] for i in range(n)]
        cov = [p or q for p, q in zip(cov_b, cov_c)]
        worst = None
        for a, b in blocks:
            m = b - a
            U = sum(cov[a:b])
            ex = alpha * U - (f * m + h[a])
            if worst is None or ex / m > worst[0]: worst = (ex / m, a, m, U, ex, h[a])
        # second half of the sample (heights larger)
        half = n // 2
        print('   delta=%.2f: covered fraction band %.3f, complexity %.3f, either %.3f (2nd half %.3f); limit bound 1-1/alpha = %.3f; with gamma: %.3f' % (
            dl, sum(cov_b) / n, sum(cov_c) / n, sum(cov) / n, sum(cov[half:]) / max(1, n - half), f / alpha, (f + (4 * alpha + 1) * gamma) / alpha))
        print('      worst block by excess/m: excess/m = %.3f at a = %d, m = %d, U = %d, alpha U - (f m + h_a) = %.1f, h_a = %.1f' % worst)
        hi_dates = [i for i in range(n) if h[i] >= 100]
        if hi_dates:
            print('      dates with h >= 100: %d, covered fraction among them %.3f' % (len(hi_dates), sum(cov[i] for i in hi_dates) / len(hi_dates)))
        for a, b in blocks:
            m = b - a
            if m >= 100:
                U = sum(cov[a:b])
                print('      block a=%d m=%d h_a=%.1f: U=%d, alpha U=%.1f vs f m + h_a=%.1f (excess/m %.3f)' % (a, m, h[a], U, alpha * U, f * m + h[a], (alpha * U - f * m - h[a]) / m))
    print('   (%.1fs)' % (time.time() - t), flush=True)

if __name__ == '__main__':
    rng = random.Random(2026)
    cyc_minus = {1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}
    def orb(x, M, s, steps=None, stop=None):
        y = [x]
        while True:
            v = y[-1]
            if stop and v in stop and len(y) > 1: break
            if steps is not None and len(y) - 1 >= steps: break
            y.append((M * v + s) // 2 if v % 2 else v // 2)
        return y
    H = 160
    # 3x+1 converging orbits: the extremal climb 2^H - 1 and a random start
    run('3x+1, x = 2^%d - 1 (to 1)' % H, orb(2**H - 1, 3, 1, stop={1}), 3)
    run('3x+1, random 600-bit start (to 1)', orb(rng.getrandbits(600) | (1 << 599) | 1, 3, 1, stop={1}), 3)
    # 3x-1 mirror (|y| form): 2^H + 1 and a random start, run until a cycle
    run('3x-1, x = 2^%d + 1 (to a cycle)' % H, orb(2**H + 1, 3, -1, stop=cyc_minus), 3)
    run('3x-1, random 600-bit start (to a cycle)', orb(rng.getrandbits(600) | (1 << 599) | 1, 3, -1, stop=cyc_minus), 3)
    # the mirror cycles and the trivial 3x+1 cycle, repeated (heights bounded: not in the asymptotic regime)
    run('3x-1 cycle through 17, 30 laps', orb(17, 3, -1, steps=11 * 30), 3)
    run('3x+1 trivial cycle 1,2, 100 laps', orb(1, 3, 1, steps=200), 3)
    # 5x+1 from 7 (an orbit believed to escape), 2500 steps; alpha = log2 5; band width 3 and 5
    y5 = orb(7, 5, 1, steps=6000)
    run('5x+1 from 7, 6000 steps', y5, 5, W=3)
    run('5x+1 from 7, 6000 steps', y5, 5, W=5)
