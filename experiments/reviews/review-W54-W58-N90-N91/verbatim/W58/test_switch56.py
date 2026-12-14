from unittest import TestCase
from itertools import product
from switch56 import children,active,root,guard,endpoint,shortcut

class TestSwitch(TestCase):
    def test_forced_return_states(self):
        self.assertEqual(children((0,4),'B'),set())
        self.assertEqual(children((0,4),'A'),{(1,9)})
        for d in range(11):
            S=(d,7*2**d-1)
            self.assertEqual(children(S,'A'),set())
            self.assertEqual(children(S,'B'),{(d+1,7*2**(d+1)-1)})
    def test_guard_and_tail_close(self):
        self.assertEqual(active(guard),root)
        for block in ('ABB','BBB'):
            self.assertEqual(active(block,root),root)
    def test_independent_search(self):
        for n in range(4):
            for tail in product(('ABB','BBB'),repeat=n):
                w=guard+''.join(tail)
                x,X=endpoint(w)
                self.assertEqual(x%8,3)
                self.assertIsNone(shortcut(X,len(w)))
    def test_detect_known_meeting(self):
        w='AAAA'+'B'*9+'AABB'
        z,X=endpoint(w)
        self.assertEqual((z,X),(829140193501179,6140741986689212))
        self.assertIsNotNone(shortcut(X,len(w)))
        self.assertIn((0,0),active(w))
    def test_avoiding_adjacent_A_is_enough(self):
        P=root|{(2,19)}
        Q=root|{(3,37)}
        self.assertEqual(active('A',root),P)
        self.assertEqual(active('B',root),root)
        self.assertEqual(active('B',P),Q)
        self.assertEqual(active('A',Q),P)
        self.assertEqual(active('B',Q),root)
    def test_all_short_tails(self):
        def verify(t):
            w=guard+t
            self.assertIsNone(shortcut(endpoint(w)[1],len(w)),w)
        for t in product('AB',repeat=9):
            if 'AA' not in ''.join(t):verify(''.join(t))
    def test_only_need_opening_AAAB(self):
        self.assertEqual(active('AAAB'[1:]),root|{(3,37)})
        for t in product('AB',repeat=10):
            if 'AA' in ''.join(t):continue
            w='AAAB'+''.join(t)
            self.assertNotIn((0,0),active(w[1:]))
            self.assertIsNone(shortcut(endpoint(w)[1],len(w)))
