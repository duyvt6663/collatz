"""Writes, for a word of n letters, the first 128 binary digits of u_i/8^(n-i), u_i = 9^(-i-1) mod 8^(n-i)."""
import sys
n = int(sys.argv[1])
for i in range(n):
    q = 8**(n-i); u = pow(9, -i-1, q)
    F = (u << 128) // q          # floor(2^128 u/q)
    print(n-i, format(F >> 64, '016x'), format(F & (2**64-1), '016x'))
