#!/usr/bin/env python3
"""Independent recount of the W06 two-sided filter (reviewer B).

Forward (binary): shortcut map T(x) = x/2 (even), (3x+1)/2 (odd).  A residue a mod 2^S
survives iff every prefix of its parity word of length j <= S has 3^k > 2^j (k = odd steps).
Parity words of length S are in bijection with residues mod 2^S, so we count words.

Backward (ternary): reverse moves x -> 2x and x -> (2x-1)/3.  After s moves with k divisions the
value is (2^s m - c)/3^k, c -> 2c (double) or 2c + 3^k (divide, then k += 1).  At the first prefix
with 2^s < 3^k the word excludes the classes m == c * 2^-s (mod 3^k) except the lift where the
endpoint is divisible by 3 (m == c * 2^-s mod 3^(k+1)).  Plus the initial restriction 3 does not divide m.
Usage: sieve.py [depth ...]
"""
import sys
from fractions import Fraction


def forward_count(S):
    # dp[k] = number of words of current length j with k odd steps and all prefixes ascending
    dp = {0: 1}
    for j in range(1, S + 1):
        nd = {}
        for k, v in dp.items():
            for kk in (k, k + 1):
                if 3 ** kk > 2 ** j:
                    nd[kk] = nd.get(kk, 0) + v
        dp = nd
    return sum(dp.values())


def backward(S):
    # largest k at a first crossing with s <= S
    kmax = max(k for s in range(1, S + 1) for k in [next(k for k in range(s + 1) if 3 ** k > 2 ** s)])
    M = 3 ** (kmax + 1)
    dead = bytearray(M)
    dead[0::3] = b"\x01" * len(range(0, M, 3))
    words = 0
    stack = [(0, 0, 0)]  # (s, k, c)
    while stack:
        s, k, c = stack.pop()
        if s == S:
            continue
        for (s2, k2, c2) in ((s + 1, k, 2 * c), (s + 1, k + 1, 2 * c + 3 ** k)):
            if 2 ** s2 < 3 ** k2:  # first crossing (parent had 2^s > 3^k)
                words += 1
                q, q1 = 3 ** k2, 3 ** (k2 + 1)
                inv = pow(2, -s2, q1)
                keep = (c2 * inv) % q1          # endpoint divisible by 3^(k+1): predecessor is a multiple of 3
                base = keep % q
                for t in range(3):
                    b = base + t * q
                    if b != keep:
                        dead[b::q1] = b"\x01" * len(range(b, M, q1))
            else:
                stack.append((s2, k2, c2))
    alive = M - sum(dead)
    return alive, M, words, kmax, dead


if __name__ == "__main__":
    depths = [int(a) for a in sys.argv[1:]] or [8, 12, 16, 20]
    for S in depths:
        f = forward_count(S)
        b, M, words, kmax, dead = backward(S)
        frac = Fraction(f, 2 ** S) * Fraction(b, M)
        # sanity: the classes of 1 and 5 mod 9 behave as W06 says
        print(f"depth {S}: forward {f}/{2**S}; backward {b}/{M} (=3^{kmax+1}, {words} crossing words); "
              f"combined {frac} = {float(frac)*100:.6f}%; class of 1 alive={not dead[1]}")
