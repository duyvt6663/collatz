import unittest
from itertools import product
from scale59 import *

class TestScale(unittest.TestCase):
    def test_winner(self):
        e=bits(U,57)
        self.assertEqual(first(e,44),(9,-8))
        self.assertEqual(first(e,45),None)
        self.assertEqual(len(e),57)
        with self.assertRaises(ValueError):bits(U,58)
    def test_exact_carries(self):
        for n in range(3,12):
            for e in product((0,1),repeat=n):
                if any(a*b for a,b in zip(e,e[1:])):continue
                v=residue(e)
                if v<=1:v+=8**n
                self.assertEqual(tuple(bits(v-1,n)),e)
                for d in (1,2,n-1):
                    k=first(e,d)
                    if k:
                        self.assertLessEqual(lower(d,k[0]),v-1)
                    if v<8**d:
                        a=v
                        for j in range(n-d):
                            a=9*a//8
                            if a>=8**d:
                                self.assertEqual(k,(j,-8))
                                break
                        else:self.assertIsNone(k)
    def test_filter_ranges(self):
        self.assertEqual(filter_check(),(0,152850489))
    def test_every_two_digit_class_and_the_finite_shadow(self):
        from fractions import Fraction
        for v in range(2,514):
            try:e=bits(v-1,2)
            except ValueError:
                self.assertNotIn(v%64,(0,8,57))
                continue
            self.assertIn(v%64,(0,8,57))
            self.assertEqual(residue(e),v%64)
        e=bits(U,57)
        t=Fraction(8,9)
        a=U+1-sum(b*t**i/9 for i,b in enumerate(e))
        for j in range(56):
            V=(a/t**j).__ceil__()
            self.assertIn(V%64,(0,8,57))
            self.assertTrue(0<=V-a/t**j<=Fraction(9,17))
    def test_filtered_identity_on_all_legal_windows(self):
        c=[-1,0,-1,-3,2,-1,-1,3,-1,1]
        for e in product([0,1],repeat=10):
            if any(x*y for x,y in zip(e,e[1:])):continue
            v=residue(e)+8**10
            w=sum(c[i]*((9**i*v-sum(e[h]*8**h*9**(i-1-h) for h in range(i)))//8**i) for i in range(10))
            self.assertTrue(0<=v-8**9*w<=152850489)
