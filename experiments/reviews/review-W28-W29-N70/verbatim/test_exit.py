import subprocess
import unittest
from crossings import label,step


def direct(k):
    all_hits={}
    early={}
    for x in range((1<<(k-1))+1,1<<k,2):
        if not label(x):continue
        i=0
        outside=True
        next_level=k+1
        while x!=1:
            if x.bit_length()==next_level and label(x):
                all_hits.setdefault(next_level,set()).add(x)
                if outside and i<k:
                    early.setdefault(next_level,set()).add(x)
                next_level+=1
            x=step(x)
            i+=1
            outside &= x>1<<k
    for j,hits in all_hits.items():
        e=early.get(j,set())
        yield [k,j-k,len(hits),len(e),len(hits-e)]


class Tests(unittest.TestCase):
    def test_last_exit_partition_matches_independent_replay(self):
        lines=subprocess.check_output(['./last_exit','16'],text=True).splitlines()
        self.assertEqual([list(map(int,r.split())) for r in lines],
                         [row for k in range(2,17) for row in direct(k)])
