"""Two-sided reality control: exact first-arrival dates d_Y for 3x+1 and its 3x-1 mirror (forward layers),
and the largest drop d_Y(H) - d_Y(T(H)) on an odd edge H -> T(H) with both endpoints above Y."""
import sys
def mk(sign):
    return lambda v: (3*v+sign)//2 if v&1 else v//2
def dates(T,Y,N):
    seen={}; layer=set(range(1,Y+1))
    for i in range(1,N+1):
        layer={z for u in layer if (z:=T(u))>Y and z not in seen}
        if not layer: break
        for z in layer: seen[z]=i
    return seen
for b in map(int,sys.argv[1:] or ['14','16','18']):
    Y=2**b
    for name,s in (('3x+1',1),('3x-1',-1)):
        T=mk(s); d=dates(T,Y,12*b)
        best=(0,None); hist={}
        for H,dh in d.items():
            if H&1:
                Z=T(H)
                if Z in d:
                    g=dh-d[Z]
                    if g>best[0]: best=(g,H)
                    if g>=5: hist[g]=hist.get(g,0)+1
        print(f'b={b} {name}: max odd-edge drop {best[0]} at H={best[1]} (d_H={d.get(best[1])}); drops>=5: {sum(hist.values())}; (alpha-1)b={0.585*b:.1f}')
