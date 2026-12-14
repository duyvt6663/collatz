from random import Random
from runs62 import pattern
from collections import Counter

def build(e):
    # Balanced combination of two affine numerators.
    if len(e)==1:return e[0]
    k=len(e)//2
    return build(e[:k])*9**(len(e)-k)+(build(e[k:])<<(3*k))

def sample(n):
    e=pattern(Random(62).getrandbits(n//4),n//4)
    den=9**n
    inv=1
    bits=1
    while bits<3*n:
        bits=min(3*n,2*bits)
        inv=(inv*(2-den*inv))% (1<<bits)
    v=build(e)*inv%(1<<(3*n))
    octal=format(v,'0%do'%n)[::-1]
    print(n,sorted(Counter(octal).items()))
    # c_0 = -8 iff the new digit is 0 and 9 R_d-e_0 >= 8^(d+1).
    # Also evaluate the first carry by the one-step shift of the full seed.
    w=9*v//8
    hit=0
    for d in range(1,n):
        mask=(1<<(3*d))-1
        if octal[d]=='0' and 9*(v&mask)-e[0]>=8<<(3*d):hit+=1
        else:continue
        assert 8*(w&mask)-9*(v&mask)+e[0]==-(8<<(3*d))
    print('minus eight at comparison one',hit,'out of',n-1,'limiting fraction',1/72)
if __name__=='__main__':sample(65536)
