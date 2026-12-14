"""Pruned exact search == full unpruned tree (winner sets at every depth), on lists up to depth 41
and on 200 random endpoints at depth 30, both signs."""
import random
from tree import layers, exact_winners
from switch_checks import seed_for, block_word, endpoint
random.seed(7)
cases = []
for lengths in [(8,), (8, 8), (9, 8), (8, 12), (8, 8, 8), (9, 8, 9)]:
    w = block_word(lengths); s = seed_for(w); cases.append((endpoint(s, len(w)), len(w), 1))
for _ in range(200):
    cases.append((random.randrange(1, 10**9), 30, random.choice((1, -1))))
for X, N, sign in cases:
    L = layers(X, N, sign)
    C = [max(l.values()) for l in L]
    M = [{y for y, c in l.items() if c == C[d]} for d, l in enumerate(L)]
    C2, M2, _ = exact_winners(X, N, sign)
    assert C == C2 and M == M2, (X, N, sign)
print("pruned == full on", len(cases), "cases")
