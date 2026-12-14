import unittest
from itertools import product
from cost68 import cheap
from recur68 import masks

class Cheap(unittest.TestCase):
    def test_two_unit_coefficients_match_direct_search(self):
        for e in product(range(2),repeat=7):
            for both in (False,True):
                for s,k in ((0,0),(4,1),(4,2)):
                    first=len(e)
                    for r in range(len(e)):
                        if both and not r:continue
                        if any(all(i in d or e[i+r]==(0 if j==r else e[i+j]) for i in range(len(e)-r))
                               for j in ([0] if both else range(r+1)) for d in masks(len(e)-r,s,k)):
                            first=r
                            break
                    self.assertEqual(first,cheap(e,s,k,both))
