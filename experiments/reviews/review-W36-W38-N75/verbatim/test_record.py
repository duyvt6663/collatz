from collections import defaultdict
from unittest import TestCase
from crossings import step
from screen import gain
from record import search, charge


def forward(k,z,a=3,sign=1):
    B=1<<k
    result=defaultdict(list)
    for x in range(B//2+1,B,2):
        y=x
        high=0
        seen=set()
        while (y,high) not in seen:
            seen.add((y,high))
            if not high:
                source=y
                time=len(seen)-1
            y=(a*y+sign)//2 if y&1 else y//2
            if y<=B:break
            high=high+1 if y>z else 0
            if high>=k:
                result[source].append((x,time))
                break
    return result


class TestRecord(TestCase):
    def test_all_small_integer_thresholds_match_forward(self):
        for k in range(2,9):
            B=1<<k
            found=defaultdict(int)
            for z in range(B,2*B+1):
                truth=forward(k,z)
                for u in range(B+1,z+1):
                    if u+gain(k,u)<=z:continue
                    self.assertEqual(sorted(truth[u]),search(k,u,z,all_paths=True)[0],(k,u,z))
                    found[u]+=bool(truth[u])
            for u,amt in found.items():
                if u+gain(k,u)<=2*B+1:
                    self.assertEqual(charge(k,u),amt)

    def test_a_budget_exhaustion_is_not_a_rejection(self):
        with self.assertRaises(RuntimeError):
            search(5,47,47,budget=0)

    def test_known_high_contributors_recover_source(self):
        for u,t in [(2551808587758695,68),(3827712881638043,69),
                    (4306176991842799,72),(6459265487764199,73)]:
            self.assertEqual(search(29,u,u)[0],[(479707247,t)])

    def test_controls_for_reverse_domains(self):
        for a,sign in [(3,-1),(5,1)]:
            for k in range(2,7):
                B=1<<k
                for z in range(B,B+B//2+1):
                    truth=forward(k,z,a,sign)
                    for u in range(B+1,z+1):
                        v=u
                        for _ in range(k):
                            v=(a*v+sign)//2 if v&1 else v//2
                            if v<=z:break
                        else:
                            self.assertEqual(sorted(truth[u]),search(k,u,z,all_paths=True,a=a,sign=sign)[0])
