# Referee recount of W175's worked example (start 63,728,127, h = 44, dates 0..375).
import importlib.util, sys
from collections import defaultdict
spec = importlib.util.spec_from_file_location('w', sys.argv[1]); w = importlib.util.module_from_spec(spec)
sys.argv=[sys.argv[0],'none']; spec.loader.exec_module(w)
x=63728127; g=w.glide(x,1)
print('first descent step', len(g), 'value', w.T(g[-1],1), 'dates 0..', len(g)-1)
h=44; C=w.corrections(g,h); print('windows', len(C), 'best F', w.best_F(g,h), 'hits', len(C)-w.best_F(g,h))
v=sorted(E for a,E in C if a==27); one=1<<h; j=0; best=(0,None)
for i in range(len(v)):
    while v[i]-v[j] > one: j+=1
    if i-j+1 > best[0]: best=(i-j+1,(v[j]/one, v[i]/one))
print('count 27 windows', len(v), 'best cover', best)
print('lhs x*sum_{j>=44} 1/y_j = %.3f' % w.lhs(g,h,x))
