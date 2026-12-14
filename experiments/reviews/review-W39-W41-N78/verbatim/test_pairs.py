import unittest
from itertools import product
from join import step, first
from pair_decode import recover, suffix_count, encode, decode, q_for


class TestPairs(unittest.TestCase):
    def test_all_short_even_gap_words_have_the_stated_residue_counts(self):
        for q in range(1,6):
            for r in range(3):
                residues=set()
                for gaps in product(range(2*r+2),repeat=q):
                    if sum(e//2 for e in gaps)>r: continue
                    # Construct a forward integer for this sequence of q blocks.
                    y=1
                    for e in gaps:
                        y=(2**(e+1)*y-1)*pow(3,-1,2**(1+sum(gaps)+q))%(2**(1+sum(gaps)+q))
                    for e in gaps[::-1]:
                        self.assertTrue(y%2)
                        y=step(y)
                        for _ in range(e):
                            self.assertFalse(y%2)
                            y=step(y)
                    residues.add(y%3**q)
                from pair_decode import residues as possible
                self.assertEqual(residues,possible(q,r))
                self.assertLessEqual(len(residues),suffix_count(q,r))
                if r==0: self.assertEqual(len(residues),2**q)

    def test_decoding_finds_exactly_the_small_first_crossings(self):
        for k in range(4,10):
            for n in range(k+1,k+5):
                actual={}
                for x in range(1<<(k-1),1<<k):
                    u=first(x,k,n)
                    if u is None:continue
                    code=encode(x,u)
                    self.assertEqual(decode(u,code),x)
                    if sum(code)<=2:
                        actual.setdefault(u,set()).add(x)
                z=1<<n
                for u in range(z-1,2*z//3,-4):
                    self.assertEqual(set(recover(k,u,z,2)),actual.get(u,set()),(k,n,u))

    def test_rounded_logarithm_is_exact(self):
        for j in range(1,1025):
            q=q_for(j)
            self.assertTrue(3**(q-1)<1<<j<=3**q)
