from pathlib import Path


def check(totals,split):
    allcounts={}
    for line in Path(totals).read_text().splitlines():
        k,*r=map(int,line.split())
        allcounts[k]=r
    assert set(allcounts)==set(range(2,30))
    seen=set()
    exceptions=[]
    worst=(0,)
    for line in Path(split).read_text().splitlines():
        k,h,r,e,l,d=map(int,line.split())
        assert r==allcounts[k][h] and max(e,l,d)<=r<=e+l+d
        assert (k,h) not in seen
        seen.add((k,h))
        prev=allcounts[k-1]
        assert d<=(prev[h+1] if h+1<len(prev) else 0)
        if k>=5:assert (e<<(h+1))<=1<<k
        if l<<(h+2)>1<<k:exceptions.append((k,h,l))
        if k>=6:worst=max(worst,(l*2**(h-k),k,h,l))
    assert seen=={(k,j) for k,row in allcounts.items() for j,count in enumerate(row) if j and count}
    return len(seen),exceptions,worst


if __name__=='__main__':
    import sys
    print(check(*sys.argv[1:]))
