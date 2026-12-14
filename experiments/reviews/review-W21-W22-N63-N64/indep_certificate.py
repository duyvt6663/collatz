"""Independent check of W21 sections 1-2 numbers with 120-digit Decimal logs (not the doc's atanh series)."""
from decimal import Decimal as Dec, getcontext
from math import gcd, floor
getcontext().prec = 120
V = 2**60; B = 2075*V; W = 2**32
ln2, ln3 = Dec(2).ln(), Dec(3).ln()
# Section 1 label checks
print("63B < 2*3^48:", 63*B < 2*3**48, " 63B < 2^77:", 63*B < 2**77, " margin 2^77/63B =", Dec(2**77)/Dec(63*B))
print("64B <= 2^78 (size label fits 46 bits):", 64*B <= 2**78)
for name,(p,q,tmax) in {"A":(114208327604,72057431991,1),"B":(217976794617,137528045312,6)}.items():
    assert gcd(p,q)==1
    delta = p*ln2 - q*ln3
    c = ln2 - Dec(q*W)/Dec(B)
    # identity: t*delta = sum ln(1+1/(3x)) < (N + (tq-N)/64)/(3B)  =>  N/t > (64*3B*delta - q)/63
    X = (64*3*Dec(B)*delta - q)/63
    r = int(X.to_integral_value(rounding="ROUND_FLOOR")) + 1
    print(name, "delta=%.6e" % delta, "c=%.6f" % c, "q*delta/c=%.6f" % (q*delta/c),
          "tmax*q*delta/(2c)=%.6f" % (tmax*q*delta/(2*c)), "bound N/t >", X, "-> r >=", r,
          "frac part", X - int(X))
