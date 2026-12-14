from unittest import TestCase
from gap import find,seed
from meeting import walk
from meeting import paths

class TestGap(TestCase):
    def test_reconstruct_each_passing_word(self):
        for n,words in paths(14):
            for w,_ in words:
                s=''
                v=w.r
                for j in range(n):
                    s+=str(v%2)
                    v=(3*v+1)//2 if v%2 else v//2
                self.assertEqual(seed(s),w.r)
    def test_simple_first(self):
        self.assertIsNone(find(5,None))
        x,y,z,w=find(6,None)
        self.assertEqual((x,y),(15,7))
    def test_no_early_family(self):
        for n in range(3,22):self.assertIsNone(find(n,3))
