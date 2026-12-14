import unittest
from itertools import product
from position_tensor import (B, START, twin, advance, observe,
                             past_residue, future_residue, triangle, certificate)


class TensorTests(unittest.TestCase):
    def test_decoders_recover_residues_for_both_signs(self):
        for sign in (1,-1):
            for x in range(1,400,2):
                y=x
                word=[]
                for _ in range(7):
                    y,a=advance(y,sign)
                    word.append(a)
                    self.assertEqual(past_residue(word,sign),y%3**len(word))
                y=x
                bits=[]
                for _ in range(10):
                    bits.append(y%2)
                    y=(3*y+sign)//2 if y%2 else y//2
                    self.assertEqual(future_residue(bits,sign),x%2**len(bits))

    def test_witness_and_twin_have_equal_prefixes_but_different_destinations(self):
        x,y=START,twin()
        for j in range(45):
            self.assertTrue(B<=x<64*B and B<=y<64*B)
            if j==44:
                break
            x,a=advance(x,1)
            y,b=advance(y,-1)
            self.assertEqual(a,b)
        self.assertEqual(observe(START,1), (48,48,(1,)))
        self.assertEqual(observe(twin(),-1), (55,55,(17,25,37,41,55,61,91)))
        self.assertEqual(observe(5,-1), (0,0,(5,7)))

    def test_no_spurious_triangles(self):
        for d in (2,3):
            A,edges=triangle(d)
            left,middle,right=edges
            triples={(i,j,k) for i,j in left for j2,k in middle
                     if j==j2 and (k,i) in right}
            self.assertEqual(triples,{(i,i+a,i+2*a) for i in range((2*d)**d) for a in A})
            for pair in edges:
                self.assertEqual(len(pair),len(triples))

    def test_short_gap_argument_on_small_cyclic_compositions(self):
        # If all gaps have length >= q and sum to tq, there are at most t.
        # With t+1 gaps there must be at least two short ones.
        for q in range(2,7):
            for t in range(1,4):
                n=t+1
                for gaps in product(range(1,t*q+1),repeat=n):
                    if sum(gaps)==q*t:
                        self.assertGreaterEqual(sum(k<q for k in gaps),2)

    def test_certificate(self):
        self.assertEqual(certificate(),[39035337309,4368978403])
