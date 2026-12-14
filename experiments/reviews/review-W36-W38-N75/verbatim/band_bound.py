from fractions import Fraction
from gate import cap


def prefixes(k,jmax):
    # Read backward from u. Tests are on reversed parity words.
    # Every suffix needs 3**a/2**s > (3/4)*(2/3)**k.
    # At an ancestor <= z it needs 3**a/2**s > 1/2.
    p=[3**i for i in range(jmax+1)]
    row=[1]
    counts=[1]
    for s in range(1,jmax+1):
        row=[0]+row
        for a in range(s):row[a]+=row[a+1]
        for a in range(s+1):
            if 4*3**k*p[a]<=3*(1<<(k+s)):row[a]=0
        counts.append(sum(n for a,n in enumerate(row) if 2*p[a]>1<<s))
    return counts


def limits(k,jmax):
    counts=prefixes(k,jmax)
    base=cap(k)
    return [min(1<<j,3*sum(counts[t]<<(j-t) for t in range(max(0,j-k+1),j+1)))*base
            for j in range(jmax+1)]


if __name__=='__main__':
    k=29
    bounds=limits(k,1024)
    for j in (22,23,29,64,100,128,192,256,512,1024):
        print(k,j,float(Fraction(bounds[j],cap(k)<<j)))
