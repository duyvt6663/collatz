# Monte Carlo for N166 (independent of the author's code).
# Mode "random": X = X0 + 3^24 j with j uniform below 3^300 (the ternary law
# conditioned on X = X0 mod 3^24).  Mode "consecutive": j = 0..J-1 (the actual
# progression; pruning makes this a heuristic check for integers).
# Failure = some path with > 24 odd inputs has multiplier >= P* = 3^22/2^34,
# i.e. length t <= tau_d = 34 + alpha (d-22).  Paths with <= 24 odd inputs were
# enumerated exhaustively (n166_enum_indep.py): none beat, only the two ties.
# Pruning: a 24-odd start of length t > TT is skipped, and a deeper node with
# t > tau_d + K is skipped; the expected missed failure is at most the skipped
# mass sum 3^(tau_d - t) (supermartingale bound of N166), which is reported.
import sys, random, math
X0 = 184775702690
AL = math.log2(3)
tau = lambda d: 34 + AL * (d - 22)
mode, S = sys.argv[1], int(sys.argv[2])
TT, K = 50, (int(sys.argv[3]) if len(sys.argv) > 3 else 12)
# 24-odd starts of length <= TT at X0, as (y0, t); at X = X0 + 3^24 j the start is y0 + 2^t j
starts = []
def enum(y, d, t):
    if d == 24:
        starts.append((y, t)); return
    r = y % 3
    if r == 0: return
    g = 1 if r == 2 else 2
    while t + g + (23 - d) <= TT:
        enum(((y << g) - 1) // 3, d + 1, t + g); g += 2
enum(X0, 0, 0)
from collections import Counter
hist = Counter(t for _, t in starts)
skipped_front = sum(n * 3 ** (tau(24) - t) for t, n in hist.items() if t > TT)  # zero by construction
# mass of 24-odd starts with TT < t <= 59 (author's histogram, reproduced) plus the author's t>=60 tail bound
H59 = {51: 1752, 52: 3076, 53: 5197, 54: 8716, 55: 14520, 56: 23997, 57: 39218, 58: 63805, 59: 102639}
omitted = sum(n * 3 ** (tau(24) - t) for t, n in H59.items() if t > TT) + 0.001671
random.seed(12345)
fails = 0; pruned = 0.0; nodes = 0; deepest = 0
for s in range(S):
    j = random.randrange(3 ** 300) if mode == 'random' else s
    fail = False
    stack = [(y0 + (j << t), 24, t) for y0, t in starts]
    while stack and not fail:
        y, d, t = stack.pop(); nodes += 1
        r = y % 3
        if r == 0: continue
        g = 1 if r == 2 else 2
        lim = tau(d + 1)
        while True:
            t2 = t + g
            if t2 > lim + K:
                pruned += sum(3 ** (lim - t3) for t3 in range(t2, t2 + 300, 2)); break
            if t2 <= lim:
                fail = True; deepest = max(deepest, d + 1); break
            stack.append((((y << g) - 1) // 3, d + 1, t2))
            g += 2
    fails += fail
p = fails / S
print('mode=%s samples=%d starts(t<=%d)=%d K=%d' % (mode, S, TT, len(starts), K))
print('failure share %.4f (s.e. %.4f); success share %.4f; deepest failing odd count %d' % (p, math.sqrt(p * (1 - p) / S), 1 - p, deepest))
print('mean pruned mass per sample %.2e; omitted start mass (t>%d incl. author tail) %.2e; nodes/sample %.0f' % (pruned / S, TT, omitted, nodes / S))
