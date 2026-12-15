#!/usr/bin/env python3
"""Calibration seed for the recommended task: k-rise bounds B_k(N).

B_k(N) = max over odd n < 2^N of the total length of the first k ascending (odd) runs of the
shortcut orbit of n (falls are not counted). Alick (2026) states B_2(N) is only slightly above N
(e.g. B_2(74) <= 84); Marshall (2026) uses B_3(N). Brute force for small N only; the mirror
3n-1 has B_k(N) = infinity (n = 1 rises forever), which is where the sign enters.
"""
def rises(n, k):
    tot = 0
    for _ in range(k):
        a = ((n + 1) & -(n + 1)).bit_length() - 1      # v2(n+1) = length of the odd run
        tot += a
        y = 3**a * ((n + 1) >> a) - 1                   # value at the local maximum
        while y % 2 == 0:
            y //= 2
        n = y
        if n == 1:
            break
    return tot

if __name__ == "__main__":
    NMAX = 22
    best2 = [0] * (NMAX + 1); best3 = [0] * (NMAX + 1)
    for n in range(1, 1 << NMAX, 2):
        N = n.bit_length()                              # n < 2^N
        r2 = rises(n, 2); r3 = rises(n, 3)
        if r2 > best2[N]: best2[N] = r2
        if r3 > best3[N]: best3[N] = r3
    m2 = m3 = 0
    for N in range(1, NMAX + 1):
        m2 = max(m2, best2[N]); m3 = max(m3, best3[N])  # B_k(N) is a max over all n < 2^N
        print(f"N={N:2d}  B_2(N)={m2:3d} (B_2-N={m2-N:+d})   B_3(N)={m3:3d} (B_3-N={m3-N:+d})")
    print("3n-1 mirror: n=1 -> (3*1-1)/2 = 1 is odd forever, so every B_k(N) is infinite.")
