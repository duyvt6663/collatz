from unittest import TestCase
from jump import loss, ledger, records, boundary_counts


def brute(x,p,cap):
    coeff=1
    for i in range(1,cap+1):
        if x&1:
            x=p*x+1
            coeff*=p
        x//=2
        if coeff<1<<i:return i
    return None


class TestBalance(TestCase):
    def test_ledger_matches_raw_steps_even_when_a_path_repeats(self):
        for p in [3,5]:
            for x in range(1,2049):
                cap=300 if p==5 else 160
                self.assertEqual(loss(x,p,cap),brute(x,p,cap))

    def test_minimum_step_jumps(self):
        self.assertEqual(list(records(200000,3,256)),[(1,2),(3,4),(7,7),(27,59),(703,81),(10087,105),(35655,135)])
        self.assertEqual(list(records(16,5,512)),[(1,5),(5,274),(7,None)])

    def test_paired_lifts_match_actual_failures(self):
        for p in (3,5):
            for n,active,exposed in boundary_counts(p,14):
                deaths=[brute(x,p,n) for x in range(1,1+(1<<n))]
                self.assertEqual(exposed,deaths.count(n))
                self.assertEqual(2*active-exposed,deaths.count(None))
