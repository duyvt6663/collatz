# own_brute_small.py - brute-force rational check of own_orders on every binary word of length 8 and 9.
# Enumerates every cover (<= k intervals, total length <= s) explicitly and solves over Q.
import itertools, subprocess, sys
from fractions import Fraction
def solvable(rows, r):
    # is column r in the span of columns 0..r-1 over the given rows?
    piv=[]
    for row in rows:
        v=[Fraction(x) for x in row]
        for pr,pc in piv:
            if v[pc]: f=v[pc]/pr[pc]; v=[a-f*b for a,b in zip(v,pr)]
        nz=[c for c in range(r+1) if v[c]]
        if nz:
            if nz[0]==r: return False
            piv.append((v,nz[0]))
    return True
def covers(m,s,k):
    yield ()
    for K in range(1,k+1):
        for starts in itertools.combinations(range(m),K):
            for lens in itertools.product(range(1,s+1),repeat=K):
                if sum(lens)>s: continue
                D=set()
                for a,l in zip(starts,lens): D.update(range(a,min(m,a+l)))
                yield tuple(sorted(D))
def order(e,s,k):
    n=len(e)
    for r in range(n+1):
        m=n-r
        for D in (covers(m,s,k) if k else [()]):
            if solvable([e[i:i+r+1] for i in range(m) if i not in D], r): return r
words=[w for L in (8,9) for w in itertools.product((0,1),repeat=L) if not any(a and b for a,b in zip(w,w[1:]))]+[w for w in itertools.product((0,1),repeat=8)]
inp=''.join('%d 0 %s\n'%(len(w),''.join(map(str,w))) for w in words)
out=subprocess.run(['./own_orders'],input=inp,capture_output=True,text=True,check=True).stdout.split('\n')
bad=0
for w,line in zip(words,out):
    got=list(map(int,line.split()[2:5]))
    exp=[order(w,0,0),order(w,4,1),order(w,4,2)]
    if got!=exp: bad+=1; print('MISMATCH',w,got,exp)
print('words',len(words),'mismatches',bad)
