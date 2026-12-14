from pathlib import Path


def check(totals,exits):
    rows={}
    for line in Path(totals).read_text().splitlines():
        k,*counts=map(int,line.split())
        rows[k]=counts
    assert set(rows)==set(range(2,30))
    seen=set()
    half_fail=[]
    for row in Path(exits).read_text().splitlines():
        k,h,r,e,l=map(int,row.split())
        assert rows[k][h]==r==e+l
        assert (k,h) not in seen
        seen.add((k,h))
        high=3**k<=1<<(k+h)
        if high: assert e==0
        assert e<<(h+1)<=1<<k
        if l<<(h+1)>1<<k: half_fail.append((k,h))
        assert l<<(h+int(not high))<=1<<k
    assert seen=={(k,j) for k,row in rows.items() for j,r in enumerate(row) if j and r}
    return len(seen),half_fail


if __name__=='__main__':
    import sys
    if not __debug__: raise RuntimeError("Use assertions")
    print(check(*sys.argv[1:]))
