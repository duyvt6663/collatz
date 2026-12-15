"""Recompute every explicit number in N172/W130, N175/W131 and N177, and test whether W131's sample table
(orders near half the window) says anything specific to Collatz: compare with random parity words."""
import math, random
q = math.log2(3); f = q - 1
print("N175/W131 constants:")
print(f"  1/(4q+2) = {1/(4*q+2):.5f}  vs f/(4q) = {f/(4*q):.5f}  (first alternative dominates: {1/(4*q+2) > f/(4*q)})")
eta = 0.75*q - 1
print(f"  terminal odd share 3/4: eta = {eta:.5f}, eta/(4q) = {eta/(4*q):.5f}  (claimed > 2.97%)")
print(f"  window factor 2 + 1/(2q) = {2 + 1/(2*q):.5f} (claimed ~2.315); 1/(8q+2) = {1/(8*q+2):.6f} (claimed > 0.0681)")
w1 = (1 + 1/(2*q))/((2 + 1/(2*q))*(4*q + 2))
print(f"  alternative-1 rate at that window = {w1:.6f} (equal to 1/(8q+2): balanced choice)")
# check 4(x+1)6^l B = 2^(U + A_r*) identity
for r in (1, 5, 40):
    l = 2*r; B = (l+1)**2 * 3**l
    lhs = math.log2(4*6**l*B); Ar = 4*q*r + 2*math.log2(2*r+1) + 2*r + 2
    assert abs(lhs - Ar) < 1e-9
print("  4(x+1)6^(2r)(2r+1)^2 3^(2r) = 2^(U + A_r*) exactly: verified for r = 1, 5, 40")
print("N172/W130 at n = 4096, x+1 <= 2^76:")
r = max(r for r in range(1, 200) if r*(r+1)//2 <= 4096)
l = 2*r; B = (l+1)**2 * 3**l
print(f"  largest r with r(r+1)/2 <= 4096: {r};  log2(4(x+1)6^l B) = {2 + 76 + math.log2(6**l * B):.1f} < 4096;  "
      f"improved: log2((4x+1)12^r) <= {math.log2(4) + 76 + r*math.log2(12):.1f}")
print("N177 explicit memory R = floor(2S + max(B, fC)) + 1, S = B + K C log2 3, for automatic words (C = 1, B -> 0):")
print("  ", [(K, math.floor(2*K*q + f) + 1) for K in range(1, 9)])

# Linear-complexity (minimal recurrence order) of c_i = 3^(-A_i) for random words vs Collatz seeds, by Hankel rank mod p
P = (1 << 61) - 1
inv3 = pow(3, P-2, P)
def min_order(bits):
    c = [1]
    for b in bits: c.append(c[-1]*inv3 % P if b else c[-1])
    n = len(c) - 1
    for r in range(1, n+1):
        # rows (c_i..c_{i+r}), i = 0..n-r ; rank < r+1 means an order-r rule exists (generic p: exact w.h.p.)
        rows = [c[i:i+r+1] for i in range(n - r + 1)]
        rank = 0; m = [row[:] for row in rows]; cols = r+1
        for col in range(cols):
            piv = next((i for i in range(rank, len(m)) if m[i][col]), None)
            if piv is None: continue
            m[rank], m[piv] = m[piv], m[rank]
            iv = pow(m[rank][col], P-2, P)
            for i in range(len(m)):
                if i != rank and m[i][col]:
                    t = m[i][col]*iv % P
                    m[i] = [(a - t*b) % P for a, b in zip(m[i], m[rank])]
            rank += 1
        if rank < r + 1: return r
    return n
random.seed(3)
for bits, n in ((16, 38), (32, 75)):
    rnd = [min_order([random.randint(0, 1) for _ in range(n)]) for _ in range(30)]
    col = []
    for j in range(30):
        x = 2**(bits-1) + j*2**(bits-8) + (j*37+1) % 251
        w = []
        for _ in range(n): w.append(x & 1); x = (3*x+1)//2 if x & 1 else x//2
        col.append(min_order(w))
    print(f"  window {n}: minimal order, random words: min {min(rnd)} max {max(rnd)};  Collatz seeds ({bits} bits): min {min(col)} max {max(col)}")
