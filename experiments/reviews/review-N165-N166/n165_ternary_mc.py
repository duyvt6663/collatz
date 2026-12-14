# Monte Carlo of N165's ternary law: X with 150 independent uniform ternary
# digits; backward search over gap lists, pruning a node of a odd inputs and
# length s when its mass 3^(alpha*a - s) < 3^-K (expected missed crossing <= pruned mass).
# Prints the same statistics as n165_forward.c.
import random, sys, math
from collections import Counter
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
S = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
K = 9
AL = math.log2(3)
hc, hm = Counter(), Counter(); ties = 0; pruned = 0.0
for _ in range(S):
    X = random.randrange(3**150)
    cnt = 1; maxa = 0; best = (0, 0); nbest = 1
    stack = [(X, 0, 0)]
    while stack:
        y, a, s = stack.pop()
        r = y % 3
        if r == 0: continue
        g = 1 if r == 2 else 2
        while True:
            a2, s2 = a + 1, s + g
            if s2 > AL * a2 + K:
                pruned += sum(3.0 ** (AL * a2 - s3) for s3 in range(s2, s2 + 200, 2)); break
            z = ((y << g) - 1) // 3
            if s2 <= AL * a2:
                cnt += int(math.floor(AL * a2 - s2)) + 1
                maxa = max(maxa, a2)
                if a2 * math.log(3) - s2 * math.log(2) > best[0] * math.log(3) - best[1] * math.log(2) + 1e-12:
                    best = (a2, s2); nbest = 1
                elif (a2, s2) == best: nbest += 1
            stack.append((z, a2, s2))
            g += 2
    hc[min(cnt, 63)] += 1; hm[min(maxa, 63)] += 1; ties += nbest > 1
print('ternary MC, %d samples, K=%d, mean pruned mass per sample %.2e' % (S, K, pruned / S))
print('|R| hist:', ' '.join('%d:%.6f' % (k, hc[k] / S) for k in sorted(hc)))
acc = 0; tl = {}
for k in sorted(hm, reverse=True): acc += hm[k]; tl[k] = acc / S
print('max odd count tail Pr(>=k):', ' '.join('%d:%.6f' % (k, tl[k]) for k in sorted(tl)))
print('tied maximum share: %.6f  (binomial s.e. %.4f)' % (ties / S, math.sqrt(ties / S * (1 - ties / S) / S)))
