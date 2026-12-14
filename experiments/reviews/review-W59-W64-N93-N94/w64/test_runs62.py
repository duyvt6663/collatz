import unittest
from fractions import Fraction
from itertools import product
from runs62 import seed,first,frequency,run,search,check

class TestRuns(unittest.TestCase):
    def test_small_words(self):
        for n in range(2,10):
            for e in product([0,1],repeat=n):
                if any(i*j for i,j in zip(e,e[1:])):continue
                v=seed(e)
                for b in e:
                    self.assertEqual(v%8,b)
                    v=9*v//8
                for d in range(1,n):
                    result=first(e,d)
                    if result is not None and result[1]==-8:
                        t=result[0]+1
                        r=seed(e[:d+t])
                        self.assertLess(r,8**d)
                        for j in range(t):
                            self.assertLess(r,8**d)
                            r=9*r//8
                        self.assertGreaterEqual(r,8**d)
    def test_intensity(self):
        self.assertEqual(frequency(1),Fraction(1,64))
        self.assertTrue(3.80e-19<float(frequency(2))<3.81e-19)
    def test_known(self):
        v=1757005233341168997617774376331015505287+1
        e=[]
        for _ in range(57):
            e.append(v%8)
            v=9*v//8
        self.assertEqual(run(e,44,1),[10])
    def test_exact_control(self):
        from replay62 import audit
        self.assertEqual(audit(),[(0,-8),(17,-8),(35,-8),(35,2)])

    def test_trigger_at_every_window(self):
        from replay62 import window
        for n in range(2,10):
            for e in product([0,1],repeat=n):
                if any(a*b for a,b in zip(e,e[1:])):continue
                for d in range(1,n):
                    M=8**d
                    for j in range(n-d):
                        c=(8*window(e[j+1:j+1+d])-9*window(e[j:j+d])+e[j])//M
                        if c:break
                    self.assertEqual(first(e,d),(j,c) if c else None)

    def test_small_search(self):
        m,t=search(4,14,2,19,Fraction(63,64),0)
        self.assertEqual(t,[1,18])
        from runs62 import pattern
        self.assertEqual(check(pattern(m,224),877,2),t)
