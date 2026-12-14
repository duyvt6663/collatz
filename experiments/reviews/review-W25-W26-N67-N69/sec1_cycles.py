"""Independent test of W25 section 1 on the generalized maps x -> (3x+q)/2^v (q odd).
Rederivation for general q: the wrap pair (A, M) maps to a pair with gap (3G+q)/4 and the pair before the
wrap has gap 2G/3, so a cycle with max A < 2*min M and every divisor 2 or 4 must satisfy
    (2^L - 3^K) * G = q * 3^(K-1),   G = 2M - A.
We find all odd cycles with starts below a bound, keep those with A < 2M, and check
(i) divisors are only 2 and 4, (ii) the permutation of the sorted values is a rotation,
(iii) the identity. For q = +1 the identity forces 2^L = 3^K + 1 (impossible for L >= 3), so no such
cycle may appear; for q = -1 it forces 3^K = 2^L + 1, i.e. (K, L) = (2, 3) and G = 3: only {5, 7}."""

def U(x,q):
    w=3*x+q; e=0
    while w%2==0: w//=2; e+=1
    return w,e

def cycles(q, N=20000, cap=10**15):
    found={}
    seen_global=set()
    for s in range(1,N,2):
        if s in seen_global: continue
        path=[]; pos={}
        x=s
        while x not in pos and x not in seen_global and 0<abs(x)<cap:
            pos[x]=len(path); path.append(x); x,_=U(x,q)
        if x in pos and x>0:
            cyc=path[pos[x]:]
            key=min(cyc); found[key]=cyc
        seen_global.update(path)
    return found

rows=[]
bad=0
for q in [qq for qq in range(-61,62,2) if qq%3]:   # q divisible by 3 hits 0 (3x+q=0)
    for key,cyc in sorted(cycles(q).items()):
        if any(v<=0 for v in cyc): continue
        M,A=min(cyc),max(cyc)
        if not A<2*M: continue
        K=len(cyc)
        es=[U(x,q)[1] for x in cyc]; L=sum(es)
        divs_ok=set(es)<= {1,2}
        srt=sorted(cyc); idx={v:i for i,v in enumerate(srt)}
        perm=[idx[U(v,q)[0]] for v in srt]
        rot=all((perm[i]-i)%K==(perm[0])%K for i in range(K))
        G=2*M-A
        ident=(2**L-3**K)*G==q*3**(K-1)
        # the rotation step needs (3A+q)/4 < (3M+q)/2, i.e. 3A < 6M+q; automatic for q=+1 and q=-1 (A odd)
        cond=3*A<6*M+q
        if K>1 and divs_ok and cond and not (rot and ident): bad+=1
        rows.append((q,M,A,K,L,G,divs_ok,rot,ident,cond))
for r in rows: print('q=%d M=%d A=%d K=%d L=%d G=%d exponents_1_or_2=%s rotation=%s identity=%s 3A<6M+q=%s'%r)
print('cycles with A<2M checked:',len(rows),' K>1, exponents in {1,2}, 3A<6M+q, but rotation or identity failing:',bad)
print('cycles failing 3A<6M+q:',[r for r in rows if not r[-1]])
print('q=+1 in-band cycles:',[r for r in rows if r[0]==1])
print('q=-1 in-band cycles:',[r for r in rows if r[0]==-1])
