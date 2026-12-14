from pathlib import Path
from test_record import forward


def check(totals,curve):
    lines=Path(curve).read_text().splitlines()
    rows=Path(totals).read_text().splitlines()
    assert len(lines)==len(rows)==28
    for k,(line,row) in enumerate(zip(lines,rows),2):
        tag,level,*counts=line.split()
        assert tag=="D" and int(level)==k
        d=list(map(int,counts))
        i,f,g,c,n,r=map(int,row.split())
        assert i==k and d[-1]==0 and all(x>=y for x,y in zip(d,d[1:]))
        assert (2*(f+c)>4**k)==(k==5)
        for j,m in enumerate(d):
            assert ((m<<(j+1))>1<<k)==(k==5 and j==5)
            if k<=16:
                assert m==len(forward(k,1<<(j+k)))
    print("Curve checks passed")


if __name__=='__main__':
    import sys
    if not __debug__: raise RuntimeError("Assertions required")
    check(*sys.argv[1:])
