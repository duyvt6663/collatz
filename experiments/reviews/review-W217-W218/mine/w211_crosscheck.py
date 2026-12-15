# Cross-check layers.py against a plain-set implementation, and against W211's step-209/210 statement.
import sys
sys.path.insert(0, '.')
from layers import layers
def T(x): return (3*x+1)//2 if x % 2 else x//2
# plain sets (same recursion as N304's compare())
Y = 65536; N = 60
layer = set(range(1, Y+1)); seen = set(layer); sizes = [Y]
for i in range(1, N+1):
    layer = {T(u) for u in layer} - seen
    seen |= layer; sizes.append(len(layer))
s2, _ = layers(Y, 1, N)
print("plain-set vs numpy layer sizes agree for Y=65536 through 60 steps:", sizes[:len(s2)] == s2)
for Y in (1394430, 1394431, 1500000, 1841894, 1841895):
    s, kept = layers(Y, 1, 215, keep=True)
    last = len(s)-1 if s[-1] else len(s)-2
    l209 = sorted(kept[209][0].tolist()) if len(kept) > 209 else []
    print("Y=%d last nonempty layer %d; L_209 = %s; |L_210| = %d" % (Y, last, l209[:5], s[210] if len(s) > 210 else 0))
