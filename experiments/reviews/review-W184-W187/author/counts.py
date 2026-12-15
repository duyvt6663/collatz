"""Count positive n-step survivors through X, including the cutoff."""
from bisect import bisect_left, bisect_right
from pathlib import Path

def subsums(weights,mod):
    sums=[0]
    for w in weights:
        sums += [(a+w)%mod for a in sums]
    return sums

def starts(n,cap):
    mod=8**n
    assert 0<cap<mod
    weights=[(-8**i * pow(9,-1-i,mod))%mod for i in range(n)]
    mid=n//2
    left=subsums(weights[:mid],mod)
    right=sorted(subsums(weights[mid:],mod))
    matches=[]
    for s in left:
        # 0 < s+t <= cap or mod < s+t <= mod+cap.
        if s<=cap:
            a=bisect_right(right,-s)
            b=bisect_right(right,cap-s)
            matches.extend(s+t for t in right[a:b])
        if s>0:
            a=bisect_right(right,mod-s)
            b=bisect_right(right,mod+cap-s,a)
            if b>a:
                matches.extend(s+t-mod for t in right[a:b])
    return sorted(matches)

def legal(z,n):
    for i in range(n):
        if z%8 not in (0,7):
            return False
        z=(9*z+7)//8
    return True

def pull(z,j):
    for _ in range(j):
        z=(8*(z-1))//9+1
    return z

def verify():
    for n in range(1,7):
        full=8**n-1
        for cap in {full,full//3,full//2,full-1}:
            assert starts(n,cap)==[z for z in range(1,cap+1) if legal(z,n)]
    for n in range(1,11):
        for k in range(1,5):
            for z in range(1,1000):
                t=z
                for _ in range(k):
                    t=(9*t+7)//8
                assert (z>=pull(8**n,k))==(t>=8**n)

if __name__=='__main__':
    verify()
    table={int(s.split()[0]):int(s.split()[1]) for s in Path('../mins180').read_text().splitlines()}
    for n in (12,16,20,24,28,32,36,40,42):
        cap=128*4**n
        data=starts(n,cap)
        assert len(data)==len(set(data)) and data[0]==table[n] and all(legal(z,n) for z in data)
        Path(f'seeds{n}.txt').write_text(''.join(f'{x}\n' for x in data))
        bound,j=max((pull(z,j),j) for j,z in enumerate(data))
        # Additional bound from knowing there are no other starts up to the cutoff.
        assert pull(cap+1,len(data))<=bound
        for i,v in enumerate(data):
            if n+i in table:
                assert pull(v,i)<=table[n+i]
        print(n,len(data),data[0],j+1,data[j],bound,round(bound/data[0],3),flush=True)

