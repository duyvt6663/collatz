"""Second enumeration, using the exact midpoint of a forward orbit."""
from bisect import bisect_left, bisect_right
from pathlib import Path

def halves(k):
    D=8**k
    A=9**k
    inv=pow(A,-1,D)
    def emit(i,c):
        if i==k:
            z=(-inv*c)%D
            yield z,(A*z+c)//D
            return
        yield from emit(i+1,9*c)
        yield from emit(i+1,9*c+8**i)
    return emit(0,0)

def midpoints(k,cap):
    D=8**k
    inv=pow(9**k,-1,D)
    target=sorted((z*inv)%D for z,_ in halves(k))
    for z,u in halves(k):
        offset=u*inv%D
        start=offset+(z==0)
        end=offset+(cap-z)//D
        assert end<offset+D
        i=bisect_left(target,start)
        j=bisect_right(target,end,i)
        for v in target[i:j]:
            yield z+(v-offset)*D
        if end>=D:
            for v in target[:bisect_right(target,end-D)]:
                yield z+(D+v-offset)*D

def lifetime(z):
    u=z
    t=0
    while u%8 in (0,7):
        assert t<300
        u=(9*u+7)//8
        t+=1
    return t,z,u%8

for n in (12,16,20,24,28,32,36,40,42):
    data=list(map(int,Path(f'seeds{n}.txt').read_text().split()))
    rows=[lifetime(z) for z in data]
    assert min(rows)[0]>=n
    longest=max(rows)[0]
    print(n, len(data), max(rows), sum(t==longest for t,_,_ in rows),flush=True)
    if n in (12,20,32,42):
        assert sorted(midpoints(n//2,128*4**n))==data
        print('Midpoint enumeration agrees',n,flush=True)
    if n==42:
        for length in range(42,longest+1):
            print('minimum',length,min(z for t,z,_ in rows if t>=length))

