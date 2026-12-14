from unittest import TestCase
import overlap as m
from itertools import product


class OverlapTests(TestCase):
    def test_at_most_one_high_in_any_subwindow_is_removed(self):
        for seq in product(range(2), repeat=8):
            brute=any(sum(seq[i:i+5])<2 for i in range(4))
            self.assertEqual(brute,tuple(i for i,x in enumerate(seq) if x) in m.forbidden(8,5))

    def test_costs_stay_within_each_destination_budget(self):
        for _,_,p,q,n,*_ in m.ROWS:
            m.audit(p,q,n,m.allocate(p,q,n,True))

    def test_backward_and_forward_match_every_cost_and_phase(self):
        from reverse_overlap import reverse
        for _,_,p,q,n,_,_,cap in m.ROWS:
            fees=m.allocate(p,q,n,True)
            sums=[0,0]
            for z,w in m.cells(p,q,n):
                hist=m.counts(z,w,p,q,n,cap,fees)
                self.assertEqual(hist,reverse(z,w,p,q,n,cap,fees))
                for i,v in enumerate(hist):
                    sums[i]+=m.fill(v,w-z)
            expected={41:[161149695658246,161149724097266],44:[316182846936499,316182870003347]}
            self.assertEqual(sums,expected[n])

    def test_exact_cutoffs_with_and_without_trimming(self):
        for row,(goal,values) in zip(m.ROWS,[
            (2325,[161149695658246,161149724097266]),
            (27402,[316182846936499,316182870003347])]):
            m.verify(row,goal,values)
