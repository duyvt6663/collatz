"""Direct odd-residue and height constraints. No offset recurrence, Python 3.10+."""
from collections import Counter


def check(top,bottom,extra):
    counts=Counter()
    # A triple (a,b,c) represents (a*H+b)/c.
    # The lower form must be smaller than the upper form for some H>=100.
    def possible(lower,upper):
        a,b,c=lower
        d,e,f=upper
        s=d*c-a*f
        return s>0 or 100*s+e*c-b*f>=0

    def extend(o,r,depth,len1,len2,small,big):
        for k in ([1] if not depth else [1,2]):
            a,b,c=o
            a,b,c=a<<k,(b<<k)-c,3*c
            if depth==0:
                a,b,c=1,0,1
            low=small+[(a,b-c,c)]
            high=big+[(a,b,c*6)]
            if k==2:
                high.append((3*a,3*b+c,c*12))
            if not all(possible(y,low[-1]) for y in high):
                continue
            if not all(possible(y,z) for y in high[len(big):] for z in small):
                continue
            # Try even the first excess-7 branch, which must fail by height.
            for l in range(3 if depth==0 else 1,len1+k+8-len2):
                d,e,f=r
                d,e,f=d<<l,(e<<l)-f,3*f
                if depth==0:
                    d,e,f=d//2,e//2,f//2
                # The original requires a class modulo c, the rival modulo f.
                h0=(-b*pow(a,-1,c))%c
                if h0%2==0:
                    h0+=c
                if not any((a*w+b)%(2*c)==c and (d*w+e)%(2*f)==f
                           for w in range(h0,2*f,2*c)):
                    continue
                more=[(d,e-f*extra,f*72)]
                if l>1:
                    more.append((3*d,3*e+f-2*f*extra,f*144))
                if not all(possible(y,z) for y in more for z in low):
                    continue
                assert 1 <= len2 + l - len1 - k <= 6
                assert depth<30
                counts[depth+1]+=1
                extend((a,b,c),(d,e,f),depth+1,len1+k,len2+l,low,high+more)
    extend((3,1,2),(3,1,2),0,0,0,[(1,-1,1)],[(bottom,0,top)])
    print(top,bottom,'total',sum(counts.values()),'last depth',max(counts))
    assert sum(counts.values())>0


if __name__=='__main__':
    check(9,8,187)
    check(51,50,241)
