"""(a) 5x+1: the orbit of 7 is believed divergent (not proved).  The chain N171-N177 applies verbatim to 5x+1
(S = {2,5}); its conclusion 'an escaping orbit has superlinear parity complexity' must then hold there.  Measure
p(m)/m on a long prefix: it is near the maximum min(2^m, L-m+1)/m, i.e. no sign of low complexity.
(b) Finite sanity check of the N171 hypothesis: for every seed x < 2^n (B = 1), how many aligned length-n parity
blocks with pairwise distinct boundary states can be spelled with at most K distinct words?  N171 says the count
is bounded for large n; N177 gives the conservative bound K^R + R - 1, R = floor(2S + max(B, fC)) + 1,
S = B + K C log2(3).  Same for the mirror 3x-1."""
import math
from common import step, factors, parity_word
alpha = math.log2(3); f = alpha - 1

w, x = parity_word(7, 20000, 5, 1)
print(f"(a) 5x+1 orbit of 7: 20000 steps, final bit length {x.bit_length()}, odd share {sum(w)/len(w):.4f}")
print("    m, p(m), p(m)/m, max possible:", [(m, factors(w, m), round(factors(w, m)/m, 1), min(2**m, len(w)-m+1)) for m in (8, 12, 16, 20, 40, 80)])

def max_blocks(n, K, k, c, B=1):
    best, arg = 0, None
    for x0 in range(1, 2**(B*n)):
        x, words, states, nb = x0, [], set(), 0
        while True:
            if x in states: break           # boundary states must be distinct
            states.add(x)
            blk = []
            for _ in range(n):
                blk.append(x & 1); x = step(x, k, c)
            t = tuple(blk)
            if t not in words:
                if len(words) == K: break
                words.append(t)
            nb += 1
            if nb > 60: break
        if nb > best: best, arg = nb, x0
    return best, arg

for (k, c) in [(3, 1), (3, -1)]:
    for K in (2, 3):
        S = 1 + K*alpha; R = math.floor(2*S + max(1, f)) + 1
        res = [(n,) + max_blocks(n, K, k, c) for n in range(6, 15)]
        print(f"(b) {k}x{'+' if c>0 else '-'}1, K={K}: max blocks (n, count, seed) = {res};  N177 bound K^R+R-1 = {K**R + R - 1} (R={R})")
