# Why W173 needs x >= 200 (or some floor): on the trivial cycle 1,2,1,2,... every window
# correction of a given odd count is constant, so F = 0 while x*sum 1/y grows without bound.
import importlib.util, sys
spec = importlib.util.spec_from_file_location('w', sys.argv[1]); w = importlib.util.module_from_spec(spec)
sys.argv=[sys.argv[0],'none']; spec.loader.exec_module(w)
p = w.orbit(1, 2000, 1)
for h in (44, 45, 200):
    print('trivial cycle, h=%d: best F = %d, x*sum_{j>=h} 1/y_j = %.1f' % (h, w.best_F(p,h), w.lhs(p,h,1)))
