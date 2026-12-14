from unittest import TestCase
from compress import layers,dominators
from test_jump import brute

class TestShorter(TestCase):
    def test_witnesses_reach_same_state_and_win(self):
        total=0
        for n,words in layers(18):
            for w,v in dominators(n,words):
                total+=1
                for x in (w.r,w.r+(1<<n)):
                    if x<=w.a//3:continue
                    endpoint=(3**w.a*x+w.B)>>n
                    y,rem=divmod((endpoint<<v.n)-v.B,3**w.a)
                    self.assertEqual(rem,0)
                    self.assertTrue(0<y<x)
                    self.assertEqual(y%(1<<v.n),v.r)
                    self.assertGreaterEqual(brute(y,3,256) or 257,brute(x,3,256) or 257)
        self.assertGreater(total,0)

    def test_initial_even_run(self):
        for z in range(7,100000,4):
            q=z+1
            k=(q&-q).bit_length()-1
            u=3**k*(q>>k)-1
            if u%4==0:
                x=3 if k==2 else z//2
                self.assertGreaterEqual(brute(x,3,300) or 301,brute(z,3,300) or 301)

    def test_residue_classes_have_actual_smaller_witnesses(self):
        for n,words in layers(21):
            for w,v in dominators(n,words):
                self.assertLess(v.r,w.r)
                self.assertEqual((3**w.a*w.r+w.B)>>n,(3**v.a*v.r+v.B)>>v.n)
                self.assertEqual(w.r+1,(v.r+1)<<(n-v.n))
