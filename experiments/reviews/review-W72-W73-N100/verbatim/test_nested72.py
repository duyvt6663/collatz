import subprocess
import unittest
from collections import Counter
from verify_tail56 import lifts
from pathlib import Path
from join68 import overlap

class Check(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=Counter()
        cls.top={}
        for row in Path('nested72.txt').read_text().splitlines():
            d,b,w,c,seed=map(int,row.split())
            cls.data[d,b,w]=c
            cls.top[d,b,w]=seed
    def test_full_histograms_agree_with_independent_endpoint_lifts(self):
        direct=Counter()
        first={}
        for d in range(2,17):
            for u,v,_,last in lifts(d):
                if not 2<=u+1<8**d:continue
                b=prev=1-last
                mask=1
                while True:
                    t=(-v)%8
                    if t>1 or t==0 and prev==1:break
                    prev=1-t
                    mask=2*mask+prev
                    v=(9*v+t)//8
                key=d,b,mask
                direct[key]+=1
                first[key]=min(first.get(key,u+1),u+1)
        self.assertEqual(direct,{k:v for k,v in self.data.items() if k[0]<=16})
        self.assertEqual(first,{k:v for k,v in self.top.items() if k[0]<=16})
    def test_counts_agree_with_translated_set_search(self):
        for d in (8,12,16,20):
            for s in range(1,7):
                self.assertEqual(sum(c for (a,b,w),c in self.data.items() if a==d and w>=2**s),overlap(d,s)[0])
    def test_all_representatives_replay_and_fail_at_reported_step(self):
        for (d,b,w),v in self.top.items():
            self.assertTrue(2<=v<8**d)
            prev=0
            for i in range(d):
                e=v%8
                self.assertLessEqual(prev+e,1)
                v=9*v//8
                prev=e
            self.assertEqual(b,prev)
            for x in bin(w)[3:]:
                self.assertEqual(v%8,int(x))
                self.assertLessEqual(prev+int(x),1)
                prev=int(x)
                v=9*v//8
            self.assertGreater(prev+v%8,1)
    def test_total_counts_are_fibonacci_minus_one(self):
        a,b=2,3
        for d in range(2,39):
            self.assertEqual(sum(c for (k,_,_),c in self.data.items() if k==d),b-1)
            a,b=b,a+b
