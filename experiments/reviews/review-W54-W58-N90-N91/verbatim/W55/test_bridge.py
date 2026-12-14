from unittest import TestCase
from gap import find,seed
from meeting import walk
from bridge import examples

class TestBridge(TestCase):
    def test_first_and_lifts(self):
        self.assertIsNone(find(30))
        z,y,u,v=find(31)
        self.assertEqual((z,y,len(u),len(v)),(431420699,13481895,31,26))
        self.assertEqual(tuple(next(t for t in range(1,100) if not walk(x,t)[2]) for x in (z,y)),(34,42))
        for k in (0,1,2,517,2**99):
            self.assertEqual(walk(z+(k<<31),31),walk(y+(k<<26),26))
    def test_words(self):
        self.assertEqual(seed("110"*4+"101"*9+"110"*2+"101"*2),examples[1][0])
        for z,n,y,m in examples:
            X,a,p=walk(z,n)
            self.assertEqual((X,a,p),walk(y,m))
            self.assertTrue(y<z and z%8==3 and m<n and p)
    def test_pure_blocks(self):
        for k in range(1,51):
            self.assertEqual(seed('110'*k),8**k-5)
            self.assertEqual(walk(8**k-5,3*k),(9**k-5,2*k,True))
