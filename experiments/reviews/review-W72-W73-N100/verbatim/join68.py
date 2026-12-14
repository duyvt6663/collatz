from fractions import Fraction
from verify_tail56 import lifts

def overlap(d,s):
    mod=8**s
    sets=[set(),set()]
    for r,v,first,last in lifts(s):
        sets[first].add((r+1)%mod)
    actual=total=0
    for r,v,first,last in lifts(d):
        if not 2<=r+1<8**d:continue
        h=(v+1)%mod
        for x,suffix in enumerate(sets):
            if x==last==0:continue
            total+=len(suffix)
            actual+=h in suffix
    return actual,Fraction(total,mod)
