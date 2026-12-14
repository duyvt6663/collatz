from fractions import Fraction as F
import math, sys
q = math.log2(3)
A, N = 137528045312, 217976794617
print('N124: A/16 =', A//16, A % 16 == 0, '; long blocks N - 25A/16 =', N - 25*(A//16))
print('N126: 230-139q =', 230 - 139*q, '; 72-42q =', 72 - 42*q)
print('W105: (2-q)/q =', (2 - q)/q)
print('W111: table total', 229530+28577+3583+479+51+5+1, '; ratios', [round(b/a, 3) for a, b in zip([262226,32696,4119,536,57,6],[32696,4119,536,57,6,1])], '; expected 1/8')
print('W111: expected seeds <= 2^76 with >= 26 triples ~', 262226/8**7)
print('W110: expected number of seeds below 2^973 ~', 7**12/2**36, '; below 2^990 ~', 7**12/2**19)
