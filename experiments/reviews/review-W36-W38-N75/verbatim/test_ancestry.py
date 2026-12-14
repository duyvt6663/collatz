from unittest import TestCase
from crossings import step
from collections import defaultdict
from ancestry import inputs,under


def direct(k,n):
    B=1<<k
    ans=defaultdict(list)
    for x in range(B//2+1,B):
        v=x
        for i in range(1,n+1):
            v=step(v)
            if v<=B:break
            ans[v].append((x,i))
    return ans


class Tests(TestCase):
    def test_all_ancestors_through_small_depth(self):
        for k in range(2,11):
            ref=direct(k,24)
            for u in set(ref)|set(range(2**k+1,2**k+151)):
                pairs,work=inputs(k,u,24)
                self.assertEqual(sorted(pairs),sorted(ref[u]),(k,u))

    def test_exact_height_ceiling(self):
        for B in (4,8,64):
            for i in range(10):
                v=B-1
                for _ in range(i):v=(3*v+1)//2
                self.assertTrue(under(B,i,v))
