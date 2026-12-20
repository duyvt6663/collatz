"""Exhaustive small-case check of the record-compression bound of N2442 (TK90) section 1.
For every start x < 2^b and every date i <= I: if i is a record for x (the multiplier 3^k/2^j at every
earlier date j is at least the one at i), then with k = odd count and z = T^i(x):
   3^k x <= 2^i z <= 3^k x + k 2^i / 3      (value squeezed)
and for each (i, k, z) the number of such starts is at most k 2^i/(3 3^k) + 1   (fiber bound)."""
from fractions import Fraction as Fr
from collections import defaultdict
import sys
b=int(sys.argv[1]); I=int(sys.argv[2])
worst_ratio=Fr(0); checked=0; groups=defaultdict(int); maxgap=Fr(0)
for x in range(1,1<<b):
    y=x; k=0
    ks=[0]; best=Fr(1)   # multiplier 3^k/2^j, record = new minimum (ties allowed)
    for i in range(1,I+1):
        if y&1: y=(3*y+1)//2; k+=1
        else: y//=2
        mult=Fr(3**k,2**i)
        if mult<=best:
            best=mult
            lhs=3**k*x; mid=2**i*y
            assert lhs<=mid and 3*(mid-lhs)<=k*2**i, (x,i)
            gap=Fr(3*(mid-lhs),2**i)   # in units: (2^i z - 3^k x)*3/2^i <= k
            groups[(i,k,y)]+=1; checked+=1
for (i,k,z),c in groups.items():
    bound=Fr(k*2**i,3*3**k)+1
    r=Fr(c)/bound
    if r>worst_ratio: worst_ratio=r; arg=(i,k,z,c,float(bound))
print(f'b={b} dates<={I}: record instances {checked}, distinct (date,count,value) groups {len(groups)}')
print('largest group size / bound:',float(worst_ratio),'at (i,k,z,size,bound)=',arg)
print('all squeeze inequalities hold; fiber bound holds:',worst_ratio<=1)
