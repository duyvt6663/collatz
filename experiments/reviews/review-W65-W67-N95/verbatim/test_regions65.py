import unittest
from itertools import product, combinations
from regions65 import cover, lift, numerator, periodic
def seed(e):
    # Solve the affine congruence once for the entire prefix.
    x=0
    for j,b in enumerate(e):x=9*x+(b<<(3*j))
    M=1<<(3*len(e))
    return x*pow(9,-len(e),M)%M

class Regions(unittest.TestCase):
    def test_cover_is_optimal_over_all_partitions(self):
        for flags in product(range(2), repeat=9):
            mark = [i for i,b in enumerate(flags) if b]
            for k in range(1,5):
                costs = []
                for splits in combinations(range(1,len(mark)),min(k,len(mark))-1 if mark else 0):
                    cuts = (0,)+splits+(len(mark),)
                    costs.append(sum(mark[r-1]+1-mark[l] for l,r in zip(cuts,cuts[1:]) if l<r))
                blocks = cover(flags,k)
                self.assertLessEqual(len(blocks), k)
                self.assertTrue(all(any(a<=i<b for a,b in blocks) for i in mark))
                self.assertEqual(sum(b-a for a,b in blocks),min(costs))

    def test_signed_intervals_telescope_for_both_comparisons(self):
        for e in product(range(2),repeat=9):
            v = [lift(e)]
            self.assertEqual(v[0],seed(e))
            for x in e:
                self.assertEqual(v[-1]%8,x)
                v.append(9*v[-1]//8)
            for p in range(1,len(e)):
                for s in (-1,1):
                    def pair(x,y): return y+s*x-(s+1)//2
                    f = [pair(x,y) for x,y in zip(e,e[p:])]
                    m = len(f)
                    for k in (1,2,3):
                        total = 0
                        for a,b in cover(f,k):
                            d = numerator(f[a:b])
                            self.assertLessEqual(abs(d),9**(b-a)-8**(b-a))
                            total += 8**a * 9**(m-b)*d
                        self.assertEqual(9**m*pair(v[0],v[p])-total,8**m*pair(v[m],v[-1]))

    def test_different_periods_clear_exactly(self):
        for a,b in product(range(1,20),repeat=2):
            words = [[1,0]*a, [0,0,1]*b, [0,1,0,0,1]*a]
            q, terms = periodic(words,[2,3,5])
            self.assertEqual(sum(terms),q*numerator(sum(words,[])))
