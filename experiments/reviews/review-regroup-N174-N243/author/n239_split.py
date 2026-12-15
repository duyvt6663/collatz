from math import gcd

def dyck(n,h=0,w=''):
    if n==0:
        if h==0:
            yield w
        return
    if h<n:
        yield from dyck(n-1,h+1,w+'U')
    if h:
        yield from dyck(n-1,h-1,w+'V')

tests = 0
for m in range(2,7):
    for S in dyck(2*m):
        if S=='UV'*m:
            continue
        for a in range(3,13):
            words=[''.join(chr(65+i) for s in S for i in (range(l) if s=='U' else range(l,a))) for l in range(a)]
            for u in range(1,a-1):
                for v in range(u+1,a):
                    z=''.join(chr(65+i) for i in range(a))
                    for i,j in zip(words[u],words[v]):
                        if i!=j:
                            z=z.replace(z[ord(i)-65],z[ord(j)-65])
                    g=gcd(a,u,v)
                    assert len(set(z))==g and all(z[i]==z[i%g] for i in range(a))
                    tests+=1
print('split equations checked',tests)
