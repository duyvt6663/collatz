from itertools import product
from unittest import TestCase
from gate import cap
from band_bound import limits,prefixes


class BoundTests(TestCase):
    def test_reverse_prefix_counts_match_explicit_words(self):
        for k in range(2,7):
            totals=[1]
            for t in range(1,14):
                n=0
                for w in product((0,1),repeat=t):
                    num=den=1
                    for bit in w:
                        num*=3 if bit else 1
                        den*=2
                        if 4*num*3**k<=den*3*2**k:break
                    else:n+=2*num>den
                totals.append(n)
            self.assertEqual(totals,prefixes(k,13))
            self.assertEqual(limits(k,13),[cap(k)*min(1<<j,3*sum(totals[t]<<(j-t)
                for t in range(max(0,j-k+1),j+1))) for j in range(14)])
