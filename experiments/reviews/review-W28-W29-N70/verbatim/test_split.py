import subprocess
import unittest
from crossings import label,step


def direct(k):
    layers={}
    for x in range((1<<(k-1))+1,1<<k,2):
        if not label(x):continue
        i=0
        dipped=False
        next_level=k+1
        while x!=1:
            if x.bit_length()==next_level and label(x):
                row=layers.setdefault(next_level,[set(),set(),set()])
                row[2 if dipped else int(i>=k)].add(x)
                next_level+=1
            x=step(x)
            i+=1
            dipped |= x<=1<<(k-1)
    return [[k,j-k,len(set.union(*v))]+list(map(len,v)) for j,v in layers.items()]


class Tests(unittest.TestCase):
    def test_three_routes_match_direct_traces(self):
        lines=subprocess.check_output(['./split','16'],text=True).splitlines()
        self.assertEqual([list(map(int,r.split())) for r in lines],
                         [row for k in range(2,17) for row in direct(k)])
