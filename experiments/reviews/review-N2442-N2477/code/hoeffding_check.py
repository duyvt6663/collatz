"""Exact check of the prefix Hoeffding count used in N2442 section 1, on real Collatz residues.
For n <= NMAX: enumerate all residues r < 2^n, follow the shortcut map for n steps, and count the residues for
which some prefix 1 <= l <= n has |2 c_l - l| >= a.  Compare with (i) the same count for all 2^n parity words
(they must agree, by the parity bijection) and (ii) the bound 2 n 2^n exp(-a^2 / (2 n))."""
from math import exp, sqrt
import sys
NMAX=int(sys.argv[1])
def T(y): return y//2 if y%2==0 else (3*y+1)//2
worst=0.0; rows=[]
for n in range(1,NMAX+1):
    # max prefix deviation for each residue
    hist={}
    for r in range(1<<n):
        y=r; c=0; m=0
        for l in range(1,n+1):
            c+=y&1; y=T(y)
            dev=abs(2*c-l)
            if dev>m: m=dev
        hist[m]=hist.get(m,0)+1
    # the same for abstract parity words via DP on (deviation, running max)
    dp={(0,0):1}
    for l in range(1,n+1):
        nd={}
        for (s,m),w in dp.items():
            for step in (1,-1):
                s2=s+step; m2=max(m,abs(s2))
                nd[(s2,m2)]=nd.get((s2,m2),0)+w
        dp=nd
    hist2={}
    for (s,m),w in dp.items(): hist2[m]=hist2.get(m,0)+w
    assert hist==hist2, n
    for a in range(1,n+1):
        cnt=sum(w for m,w in hist.items() if m>=a)
        bound=2*n*(1<<n)*exp(-a*a/(2*n))
        assert cnt<=bound, (n,a,cnt,bound)
        ratio=cnt/bound
        if ratio>worst: worst=ratio; arg=(n,a,cnt,bound)
    rows.append(n)
print(f'n = 1..{NMAX}: residue counts equal parity-word counts for every threshold; bound holds for every integer a')
print('largest count/bound = %.4f at n=%d a=%d (count %d, bound %.1f)'%(worst,arg[0],arg[1],arg[2],arg[3]))
