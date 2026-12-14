#!/usr/bin/env python3
"""Constants in W124/W125 recomputed in 50-digit arithmetic."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 50
ln = lambda x: Dm(x).ln()
l2 = lambda x: ln(x) / ln(2)
q = ln(2) / ln(3)
alpha = -q*l2(q) - (1-q)*l2(1-q)
print('q =', q); print('alpha =', alpha)
print('example 1: (1+0.14)/alpha - 1.2 =', Dm('1.14')/alpha - Dm('1.2'), '(must be > 0)')
print('example 2: 2/alpha - 1.2 =', 2/alpha - Dm('1.2'), '(sup of c as theta -> 1; claim c = 0.90)')
print('  theta needed for c = 0.90 at P = 1.2:', Dm('2.1')*alpha - 1)
print('W121 range: 1/(-log2 0.5785) =', 1/(-l2(Dm('0.5785'))))
print('2/alpha (upper end for any c>0 with theta<1):', 2/alpha)
print('W99 shell bases (must be < 2):', Dm(3)**Dm('0.6'), Dm('1.5'), Dm(3)/Dm(2)**Dm('0.6'))
lam = l2(q/(1-q)); print('lambda =', lam)
