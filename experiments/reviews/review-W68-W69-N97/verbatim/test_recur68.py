import unittest
from itertools import product, combinations
from fractions import Fraction
from recur68 import solve, masks, control
from random import Random

def brute(e,s,k):
    for r in range(len(e)+1):
        for t in range(min(s,len(e)-r)+1):
            for D in combinations(range(len(e)-r),t):
                if sum(i-1 not in D for i in D)>k:continue
                piv = {}
                for i in range(len(e)-r):
                    if i in D:continue
                    row = list(map(Fraction,e[i:i+r+1]))
                    for j,x in enumerate(row):
                        if not x:continue
                        if j not in piv:
                            piv[j]=[a/x for a in row]
                            break
                        row[:]=[a-x*b for a,b in zip(row,piv[j])]
                if r not in piv:return r

class Check(unittest.TestCase):
    def test_forward_order_is_exact_and_coefficients_replay(self):
        for e in product(range(2),repeat=7):
            for s,k in ((0,0),(2,1),(2,2),(4,2)):
                r,C,D=solve(e,s,k)
                self.assertEqual(r,brute(e,s,k),(e,s,k))
                self.assertEqual(len(C),r+1)
                self.assertGreater(C[-1],0)
                self.assertLessEqual(len(D),s)
                self.assertLessEqual(sum(i-1 not in D for i in D),k)
                for i in range(len(e)-r):
                    if i not in D:self.assertEqual(sum(x*y for x,y in zip(e[i:],C)),0)

    def test_masks_exhaust_all_placements(self):
        for m in range(4,13):
            for k in (1,2):
                expected={c for c in combinations(range(m),4) if sum(i-1 not in c for i in c)<=k}
                self.assertEqual(set(masks(m,4,k)),expected)
    def test_controls_match_composition(self):
        rng=Random(42)
        for n in range(24,58):
            for a in range(1,(n+1)//2+1):
                e=control(n,a,rng)
                self.assertEqual((len(e),sum(e)),(n,a))
                self.assertFalse(any(x*y for x,y in zip(e,e[1:])))
