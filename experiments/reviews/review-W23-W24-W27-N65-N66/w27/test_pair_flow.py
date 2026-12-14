import unittest
from pair_flow import costs, score
import overlap as w


class PairFlowTests(unittest.TestCase):
    def test_combined_histograms_reproduce_the_untrimmed_counts(self):
        for _,_,p,q,n,_,_,cap in w.ROWS:
            fees=w.allocate(p,q,n,True)
            for z,r in list(w.cells(p,q,n))[::16]:
                hist=costs(z,r,p,q,n,cap,fees)
                self.assertEqual([sum(x) for x in zip(*hist)],w.counts(z,r,p,q,n,cap,fees)[0])

    def test_tilt_by_pair_and_exact_period_brackets(self):
        from pair_flow import certify
        self.assertEqual([certify(row) for row in w.ROWS],[2323,27387])
