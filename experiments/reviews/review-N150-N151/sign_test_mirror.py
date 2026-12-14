# Sign test for N151's residue lemmas: the 3n-1 mirror (inverse odd y->(2y+1)/3 on y=1 mod 3).
from math import log2, floor
al=log2(3)
def has_fast(Y,D,sign):
    stack=[(Y,0,0)]
    need=2 if sign>0 else 1
    while stack:
        y,l,o=stack.pop()
        if o>=1 and l<=al*o: return True
        if l>=floor(al*D) or o>=D: continue
        stack.append((2*y,l+1,o))
        if y%3==need: stack.append(((2*y-sign)//3,l+1,o+1))
    return False
for D in range(2,10):
    M=3**D
    plus={R for R in range(1,M+1) if not has_fast(R,D,+1)}
    minus={R for R in range(1,M+1) if not has_fast(R,D,-1)}
    assert {(-R)%M or M for R in plus}==minus
    print('D=%d no-fast fraction 3n+1: %.4f  3n-1: %.4f  (sets are negatives of each other)'%(D,len(plus)/M,len(minus)/M))
# the base point used in N151's proof: endpoint 1
print('3n-1: is the endpoint 1 fast?', has_fast(1,5,-1), '  3n+1:', has_fast(1,5,+1))
