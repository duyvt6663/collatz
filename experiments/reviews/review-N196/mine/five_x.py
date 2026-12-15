#!/usr/bin/env python3
"""Char-0 comparison for N196 assertion 2 (referee review-N196): the 5x+1 orbit of 7
(shortcut map y -> y/2 or (5y+1)/2; believed, not proved, to diverge).  N196's proof with
log2 5 in place of log2 3 predicts p_N(k) >= (N-k)/log2(5) - o(N) if the orbit grows linearly."""
import math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
y = 7; bits = []; logs = []
for j in range(N):
    logs.append(y.bit_length())
    bits.append('1' if y & 1 else '0')
    y = (5 * y + 1) // 2 if y & 1 else y // 2
w = ''.join(bits)
print(f'N={N}: log2 y_N ~ {y.bit_length()}, slope {y.bit_length()/N:.3f}; min log2 y_j / j over j>=N/10: {min(logs[j]/j for j in range(N//10, N)):.3f}')
for theta in (0.02, 0.05, 0.1):
    k = int(theta * N)
    p = len({w[i:i+k] for i in range(N - k + 1)})
    print(f'theta={theta}: k={k}, p_N(k)={p} (all windows distinct: {p == N-k+1}); predicted floor (N-k)/log2 5 = {(N-k)/math.log2(5):.0f}')
