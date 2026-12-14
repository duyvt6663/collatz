import unittest
from meeting import paths,certificates,walk

class Meetings(unittest.TestCase):
    def test_shortcut_411(self):
        self.assertEqual(walk(411,9),(587,6,True))
        self.assertEqual(walk(391,1),(587,1,True))
        self.assertEqual(walk(411,14)[2],True)
        self.assertEqual(walk(391,7)[2],False)
    def test_exact_all_lifts(self):
        hits=0
        for n,words in paths(14):
            for w,v,y in certificates(words):
                hits+=1
                for k in (0,1,10):
                    z=w.r+(k<<n)
                    smaller=y+((k*3**(w.a-v.a))<<v.n)
                    X,a,p=walk(z,n)
                    Y,b,q=walk(smaller,v.n)
                    self.assertTrue(p and q and X==Y and smaller<z and a==w.a and b==v.a)
                    self.assertGreater(3**b<<n,3**a<<v.n)
        self.assertGreater(hits,10)
    def test_brute_comparison(self):
        previous={}
        for n,words in paths(11):
            for w,candidates in words:
                actual=set()
                for v in candidates:
                    if v.a<=w.a:
                        y=((w.end<<v.n)-v.B)//3**v.a
                        actual.add((v.n,y))
                self.assertEqual(actual,{(m,y) for m,y,b in previous.get(w.end,[]) if b<=w.a and (3**b<<n)>(3**w.a<<m)})
            for y in range(1,(1<<11)+12):
                X,b,p=walk(y,n)
                if p:previous.setdefault(X,[]).append((n,y,b))
