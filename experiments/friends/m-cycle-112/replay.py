"""Recalculate maxima from N only and rerun the grouped exclusion."""
import argparse
import subprocess
from time import monotonic
from calibration import calibration
from certificate import load, bounds, assess, frontier, cycle_checks, extended

if __name__=='__main__':
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',nargs='?',choices=('short','lean','full'),default='short')
    mode=parser.parse_args().mode
    t0=monotonic()
    calibration()
    cmds={2:'two',3:'three',4:'four'}
    results={}
    rows=load()
    if mode!='full':
        baseline=[tuple(map(int,line.split())) for line in open(mode+'.txt')]
        selected={(r,n) for r,n,b in baseline}
        assert all(rows[r,n]==b for r,n,b in baseline)
        rows={k:v for k,v in rows.items() if k in selected}
        assert len(rows)==len(selected)
    for r,cmd in cmds.items():
        ns=sorted(n for s,n in rows if s==r)
        if not ns: continue
        start=monotonic()
        output=subprocess.check_output(['./'+cmd,*map(str,ns)],text=True)
        for line in output.splitlines():
            s,n,b,*word=map(int,line.split())
            assert s==r and b==rows[s,n]==sum(word[::2])
            results[s,n]=b
        print(cmd,len(ns),round(monotonic()-start,2),'seconds',flush=True)
    assert rows==results
    assert assess(bounds(results),111)
    if mode=='short':
        caps=bounds(results)
        from certificate import ranges, ranks, X
        from fractions import Fraction
        for (a,b,gap),lo,hi in zip(ranges,('358','63','23','8','.210','1e-11'),
                                   ('111','8.133','4.133','2.133','.133','2e-43')):
            hs=ranks(caps,111,a)
            assert X*gap>Fraction(lo)
            assert sum(Fraction(X,2**h) for h in hs)<=Fraction(hi)
        assert dict(caps)[74][111]==163943734452010228399
    if mode=='full':
        checks=cycle_checks()
        for (r,n),pair in checks.items():
            arg={4:'-',5:'+'}[r]+str(n)
            out=subprocess.check_output(['./four',arg],text=True).split()
            assert out[:3]==['cycle',str(r),str(n)] and tuple(map(int,out[3:]))==pair
        results=extended(results,checks)
    frontier(results)
    print(mode,'passed in',round(monotonic()-t0,2),'seconds')
