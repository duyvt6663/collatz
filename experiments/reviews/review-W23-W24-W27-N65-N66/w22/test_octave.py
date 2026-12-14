import unittest
from octave import longest, advance

class Tests(unittest.TestCase):
    def test_small_intervals_against_exhaustion(self):
        for sign in (1,-1):
            for low,cap in [(10,20),(19,27),(33,100),(145,145),(310,420),(1500,3000)]:
                best=[]
                for x in range(low|1,2*cap,2):
                    seq=[x]
                    while True:
                        y=advance(seq[-1],sign)
                        if min(seq+[y])<low or max(seq+[y])>=2*min(cap,min(seq+[y])):
                            break
                        seq.append(y)
                    if len(seq)>len(best):best=seq
                self.assertEqual(longest(low,cap,sign)[0],len(best))

    def test_midpoint_counts_equal_forward_counts(self):
        from midpoint import groups
        for sign in (1,-1):
            for cap in (2075,3781,44247):
                length,seq,h=longest(2075<<60,cap<<60,sign)
                for n in (38,length,length+1):
                    found=list(groups(n,cap<<60,sign))
                    num=sum(c for y,c in found)
                    self.assertEqual(num,h[n-1][1] if n<=length else 0)
                    if n==length:
                        self.assertEqual(found,[(seq[-1],1)])

    def test_all_six_million_windows_reach_below_the_bound(self):
        from midpoint import certify
        from octave import descend
        for n,cap,expected in [(35,3781,(3084003,218)),(38,44247,(2976093,213))]:
            self.assertEqual(descend(n,cap),expected)
            self.assertEqual(certify(n,cap,1),expected)
