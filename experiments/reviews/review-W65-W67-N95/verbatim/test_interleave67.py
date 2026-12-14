import unittest
from interleave67 import stage, controls, longest
from regions65 import lift, numerator
from math import lcm

class Interleave(unittest.TestCase):
    def test_every_rotation_has_the_same_denominator_bound(self):
        for a in (4,8,16):
            w = stage(a)
            self.assertEqual(len(w),8*a*(a+1))
            q = lcm(9**(8*a)-8**(8*a),9**(8*a+8)-8**(8*a+8))
            h = controls(a)
            self.assertEqual(len(h),len(w))
            self.assertEqual(q*numerator(w),h[0]*(9**len(w)-8**len(w)))
            for i,e in enumerate(w):
                self.assertTrue(0<=h[i]<=q)
                self.assertEqual(9*h[i]-e*q,8*h[(i+1)%len(w)])
            self.assertGreaterEqual(q*lift(w),8**len(w))

    def test_no_shift_gives_a_long_equal_or_opposite_run(self):
        e = []
        for a in (4,8,16):
            e += stage(a)
            self.assertLessEqual(longest(e),32*(a+1)*(2*(a.bit_length()-2)+1))
