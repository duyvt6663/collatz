"""Control: is the delay at H caused by X = 1 mod 3^p?  Take X = X0 + 2^37 t over many t, cutoff Y = X-1
(so U <= Y < X), and compute d_Y(H) exactly.  W220 (1) predicts d_Y(H) >= 37 + ceil(alpha p) with p = v_3(X-1)
(and >= 37 when p = 0).  Report the actual minimum and maximum of d_Y(H) - 37 for each p."""
import sys
from collections import defaultdict
sys.path.insert(0,__file__.rsplit('/',1)[0])
from exact_times import dY, T
X0=128776921083; H0=176419688953; Z0=264629533430
def v3(n):
    k=0
    while n%3==0: n//=3; k+=1
    return k
res=defaultdict(list); viol=0
for t in range(1,1500):
    X=X0+(t<<37); Y=X-1; H=H0+2*3**23*t; Z=Z0+3**24*t
    p=v3(X-1); lb=37+(3**p).bit_length() if p else 37
    assert dY(Z,Y,35)==35
    d=dY(H,Y,lb+40)
    if d is not None and d<lb: viol+=1
    res[p].append(d)
for p in sorted(res):
    ds=[d for d in res[p] if d is not None] or [None]
    print(f'p={p}: {len(res[p])} values of t, lower bound {37+(3**p).bit_length() if p else 37}, '
          f'actual d_Y(H) min {min(ds) if ds[0] else '>'+str(37+(3**p).bit_length()+40)} max {max(ds) if ds[0] else '-'}, unresolved {len(res[p])-len(ds)}')
print('violations of (1):',viol)
