"""M_t(29) * t^1.5 / 2^(D t) for large t (float DP in scaled units; thresholds exact
via integer comparison of the minimal admissible odd count)."""
import math
k = 29; p = math.log(2)/math.log(3); D = -p*math.log2(p) - (1-p)*math.log2(1-p)
TMAX = 16384
def amin(s):  # least a with 4*3^k*3^a > 3*2^k*2^s
    a = max(0, int((s*math.log(2) + k*math.log(2) + math.log(3) - math.log(4) - k*math.log(3))/math.log(3)) - 2)
    while not 4*3**k*3**a > 3*2**k*2**s: a += 1
    return a
def aend(s):  # least a with 2*3^a > 2^s
    a = max(0, int((s-1)*p) - 2)
    while not 2*3**a > 2**s: a += 1
    return a
row = {0: 1.0}; scale = 2**(-D)
marks = {256, 512, 1024, 2048, 4096, 8192, 16384}
for s in range(1, TMAX+1):
    lo = amin(s); new = {}
    for a, n in row.items():
        for b in (0, 1):
            if a+b >= lo: new[a+b] = new.get(a+b, 0.0) + n*scale
    row = new
    if s in marks:
        e = aend(s)
        M = sum(n for a, n in row.items() if a >= e)
        print(s, 'M_t*t^1.5/2^(Dt) = %.1f' % (M * s**1.5))
