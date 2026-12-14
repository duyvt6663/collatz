from pathlib import Path
from decode import routes,cut
from test_decode import brute


def audit(file):
    assert __debug__
    levels={}
    tails={}
    for line in Path(file).read_text().splitlines():
        kind,j,*row=line.split()
        (levels if kind=='level' else tails)[int(j)]=list(map(int,row))
    assert set(levels)==set(range(2,30))
    for k in range(2,21):
        items=list(brute(k))
        vals={y for x,y in items}
        full=max(s for s in range(k+1) if len({v%(1<<s) for v in vals})==1<<s)
        assert levels[k]==[len(items),len(vals),full]
    assert all(a==b for a,b,_ in levels.values())
    assert levels[29]==[1642808,1642808,17]
    for s,(observed,worst,single,example) in tails.items():
        assert worst<=1<<(29-cut(29,s))
        assert single+2*(observed-single)<=levels[29][0]
        assert levels[29][0]<=single+worst*(observed-single)
    assert tails[29]==[1641297,2,1639786,1]
    for s in (20,24,29):
        assert len(list(routes(29,s,84119225435%(1<<s))))==tails[s][-1]
    print("Census checks passed")
    for k in range(2,40):
        assert not list(routes(k,k,(1<<k)-1)),k
    print("No all-odd length-k match at levels 2 through 39")


if __name__=='__main__':
    import sys
    if not __debug__: raise RuntimeError("Assertions required")
    audit(sys.argv[1])
