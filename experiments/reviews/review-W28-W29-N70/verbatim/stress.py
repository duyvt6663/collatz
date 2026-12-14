"""Recompute structured trajectories and check the published peak envelope."""
import re
from pathlib import Path


def trace(x):
    path=[x]
    while x!=1:
        x=(3*x+1)//2 if x%2 else x//2
        path.append(x)
        if len(path)>200000:
            raise ArithmeticError("unresolved path")
    levels={}
    for i,v in enumerate(path[:-1]):
        if v%4!=3:
            continue
        k=v.bit_length()
        if k in levels or path[i+1]<=1<<k or i+k>=len(path):
            continue
        if min(path[i+1:i+k+1])>1<<(k-1):
            levels[k]=v
    return max(path),levels


def scan_records(file):
    data=Path(file).read_text()
    rows=re.findall(r'<tr><td>([0-9]+)</td><td>([0-9]+)</td><td>([0-9]+)</td>',data)
    rows=[tuple(map(int,row)) for row in rows if int(row[0])<=97]
    assert [i for i,x,m in rows]==list(range(98))
    trials=[]
    for i,x,m in rows:
        peak,levels=trace(x)
        assert peak==m
        if i>=2:
            assert levels
            k=x.bit_length()
            trials.append((max(levels)-2*k,i,x,k,max(levels)))
    gaps=[]
    for k in range(2,72):
        ceiling=max(m for i,x,m in rows if x<1<<k)
        if ceiling>1<<(2*k+1):
            gaps.append(k)
        assert ceiling<=1<<(2*k+3)
    return len(trials),max(trials),gaps


def lifts(top):
    total=kept=0
    closest=None
    largest=None
    for k in range(12,top+1):
        layers={}
        for a in range(24,33):
            x=(a<<(k-5))-1
            peak,hits=trace(x)
            total+=1
            if k not in hits or hits[k]!=x:
                continue
            kept+=1
            item=(max(hits)-2*k,k,a,max(hits))
            if closest is None or item>closest: closest=item
            large=(max(hits)-k,k,a,max(hits))
            if largest is None or large>largest: largest=large
            for j,v in hits.items():
                if j>=k:
                    layers.setdefault(j,set()).add(v)
        for j,values in layers.items():
            assert len(values)<<(j-k)<=1<<k
    return total,kept,closest,largest


def read_counts(file):
    lines=Path(file).read_text().splitlines()
    assert len(lines)==28
    for k,row in enumerate(lines,2):
        level,*counts=map(int,row.split())
        assert level==k and counts[-1]==0
        assert all(b<=a for a,b in zip(counts,counts[1:]))
        assert all((r<<h)<=1<<k for h,r in enumerate(counts))
    return level,counts


if __name__=='__main__':
    import sys
    if not __debug__:raise RuntimeError("Use assertions")
    print(read_counts(sys.argv[1]))
    print(scan_records(sys.argv[2]))
    print(lifts(256))
