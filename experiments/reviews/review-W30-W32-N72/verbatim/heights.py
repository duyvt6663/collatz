from collections import defaultdict
from pathlib import Path
from crossings import step, label


def summary(path):
    strata=defaultdict(list)
    for line in Path(path).read_text().splitlines():
        level,v,x,y,_,t=map(int,line.split())
        z=x
        for i in range(t):
            if i==29: assert z==y
            if i: assert z>1<<29
            z=step(z)
        assert z==v and label(z)
        strata[level].append((y.bit_length()-29,t-29,v,x,y))
    for l,rows in sorted(strata.items()):
        h,t,v,x,y=zip(*rows)
        print(l,len(rows),len(set(v)),min(h),max(h),min(t),max(t),x[y.index(min(y))],x[t.index(max(t))])


if __name__=='__main__':
    import sys
    if not __debug__: raise RuntimeError("Assertions required")
    summary(sys.argv[1])
