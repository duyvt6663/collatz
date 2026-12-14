"""Referee control: balanced rational cycles (3x+k with k = 2^p - 3^q) show that the W19 conclusion
mean(M/x) < ~0.62 is false without integrality at the scale of M.  All heights are 0 there, so U = 0,
and mean(M/x) tends to 1/(2 ln 2) = 0.7213.  The W19 count escapes this only because the start
interval for integer x is k times wider than for y = x/k, which makes the residue count vacuous."""
from math import log
for p, q in [(485, 306), (24727, 15601)]:
    k = 2**p - 3**q
    assert k > 0
    word = [((i + 1) * p) // q - (i * p) // q for i in range(q)]   # balanced (Christoffel) word
    s = [0]
    for a in word: s.append(s[-1] + a)
    S = sum(3**(q - 1 - j) * 2**s[j] for j in range(q))
    x = S; xs = []
    for a in word:
        xs.append(x); y = 3 * x + k; assert y % 2**a == 0; x = y >> a; assert x % 2
    assert x == S                       # closes after q odd steps
    M = min(xs)
    mean = sum(M / v for v in xs) / q
    print(f"p/q={p}/{q}: k has {k.bit_length()} bits, M/k = {M / k:.3f}, mean(M/x) = {mean:.6f}, 1/(2 ln 2) = {1/(2*log(2)):.6f}")
