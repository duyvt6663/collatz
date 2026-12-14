from collections import defaultdict
from pathlib import Path
from crossings import step, label


def audit(routes,exits):
    targets={int(line.split()[1])+29:int(line.split()[2])
             for line in Path(exits).read_text().splitlines()
             if line.startswith("29 ") and int(line.split()[1])>=14}
    levels=defaultdict(list)
    for line in Path(routes).read_text().splitlines():
        l,v,x,y,w,t=map(int,line.split())
        assert x.bit_length()==29 and label(x) and t>=29 and v.bit_length()==l
        path=[x]
        for _ in range(t):path.append(step(path[-1]))
        assert min(path[1:])>2**29 and path[-1]==v and path[29]==y and label(v)
        assert not any(z.bit_length()==l and label(z) for z in path[:-1])
        assert w==next((z for z in path[29:] if z>1<<y.bit_length()),0)
        levels[l].append((x,y,w,v,t))
    assert set(levels)==set(targets)
    for l,rows in sorted(levels.items()):
        counts=[len({row[i] for row in rows}) for i in range(4)]
        assert counts[0]==len(rows) and counts[3]==targets[l]
        print(l,*counts,sum(row[2]==0 for row in rows))
    print(levels[49][:5])


if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError("Use assertions")
    audit(*sys.argv[1:])
