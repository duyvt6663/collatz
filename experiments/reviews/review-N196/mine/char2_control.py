#!/usr/bin/env python3
"""Function-field control for N196 (referee review-N196).
Matthews-Leigh map on F2[x]: U(f) = f/x if f(0)=0, else ((1+x)^2 f + 1)/x.  Polynomials are ints
(bit i = coefficient of x^i).  The orbit of 1+x+x^3 provably diverges.  Every non-Subspace step of
N196 has a verbatim analogue here (degree replaces log2|.|, deg (1+x)^2 = 2 replaces log2 3, and the
partial-sum estimate (4) holds exactly in the non-archimedean degree norm).  If the analogue of
N196 assertion 2 held, a linearly growing orbit would need p_N(k) >= (N-k)/2 - o(N).
We measure it."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
f = 0b1011  # 1 + x + x^3
bits = []; degs = []
for j in range(N):
    degs.append(f.bit_length() - 1)
    if f & 1:
        bits.append('1'); f = ((f ^ (f << 2)) ^ 1) >> 1
    else:
        bits.append('0'); f >>= 1
w = ''.join(bits)
print(f'N = {N}: deg y_N = {f.bit_length()-1}, deg/j at j=N/4, N/2, N: '
      f'{degs[N//4]/(N//4):.3f} {degs[N//2]/(N//2):.3f} {(f.bit_length()-1)/N:.3f}')
start = N // 10
print(f'min deg y_j / j over j >= N/10: {min(degs[j]/j for j in range(start, N)):.3f}')
for theta in (0.02, 0.05, 0.1):
    k = int(theta * N)
    p = len({w[i:i+k] for i in range(N - k + 1)})
    need = (N - k) / 2
    print(f'theta={theta}: k={k}, p_N(k)={p} = {p/k:.2f}k ; analogue of N196 assertion 2 needs about (N-k)/2 = {need:.0f}')
