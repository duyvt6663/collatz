import unittest
from join import first, block, witness, label, cost, power, verify, step, order


class CheckJoins(unittest.TestCase):
    def test_four_bit_sources_and_the_false_join(self):
        self.assertEqual([{first(x,4,n) for x in range(8,16)}-{None}
                          for n in (4,5,6)], [{15},{23},set()])
        self.assertEqual(first(31,4,6),47)
        self.assertEqual(23%8,31%8)

    def test_all_ones_fragment_is_sharp_by_enumeration(self):
        for k in (4,6,8):
            for c in range(2,9):
                n=k+c+2
                z=1<<n
                for h in range(1,5):
                    def admissible(x):
                        chain=block(x,k,n,h)
                        return len(chain)==h+1 and all((u+1)%(1<<(n+i-c))==0
                                                       for i,u in enumerate(chain))
                    self.assertEqual(any(admissible(x) for x in range(z-1,2*z//3,-(1<<(n-c)))),
                                     cost(h)<=c,(k,c,h))

    def test_mixed_labels_at_initial_and_later_levels(self):
        for k in (48,49,64,127,256):
            for n in range(k,k+65):
                verify(k,n)

    def test_valuation_on_all_small_sustained_odd_connections(self):
        for k in range(4,11):
            for n in range(k,k+5):
                z=1<<n
                for x in range(z-1,2*z//3,-4):
                    if order(x)<power(k): continue
                    pair=block(x,k,n,1)
                    self.assertEqual(len(pair),2)
                    t=1 if step(step(x))>2*z else 2
                    self.assertEqual(pair[1],step(x) if t==1 else step(step(x)))
                    self.assertEqual(order(pair[1]),order(x)-t)
