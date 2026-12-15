from collections import defaultdict
from fractions import Fraction

def check(points, q):
    offsets = sorted(z-q*t for t,z in points)
    fixed = max(sum(u <= v <= u+1 for v in offsets) for u in offsets)
    peak = 1
    for u,v in points:
        events = []
        for t,z in points:
            if u == t: continue
            a,b = Fraction(z-v,t-u),Fraction(z-v+1,t-u)
            if a>b: a,b = b,a
            events += [(a,-1),(b,1)]
        hits = 1
        for _,kind in sorted(events):
            hits -= kind
            peak = max(peak,hits)
    return fixed,peak

x = 63728127
y = [x]
while y[-1] >= x:
    t = y[-1]
    y.append((3*t+1)//2 if t%2 else t//2)
h = 44
assert len(y) == 377
groups = defaultdict(list)
for i in range(len(y)-1-h):
    a = sum(t%2 for t in y[i:i+h])
    groups[a].append((y[i], y[i+h]))
totals = [0,0,0]
for a,points in sorted(groups.items()):
    q = Fraction(3**a,1<<h)
    row = [len(points),*check(points,q)]
    print(a,*row)
    totals = [u+v for u,v in zip(totals,row)]
print(totals)
