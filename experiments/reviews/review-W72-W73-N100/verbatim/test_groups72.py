import unittest
from groups72 import profiles, rates, residue, census
from verify_tail56 import lifts

class CheckGroups(unittest.TestCase):
    def test_lookahead_residues_match_direct_iteration(self):
        for q in range(1,6):
            for r,_,_,_ in lifts(q):
                v=r+1
                t=''
                for i in range(q):
                    t+=str(v%8)
                    v=9*v//8
                self.assertEqual(residue(t),(r+1)%8**q)
    def test_survivors_partition_by_last_digit_and_state_at_every_stage(self):
        for d in (8,14,18):
            for j in (0,1,2):
                for q in (2,3,4):
                    direct={}
                    for u,v,_,x in lifts(d):
                        if not 2<=u+1<8**d:continue
                        prev=1-x
                        v+=1
                        for i in range(j+q+1):
                            if i==j:key=prev,v%8**q
                            e=v%8
                            if prev+e>1:break
                            prev=e
                            v=9*v//8
                            if i==j+q-1:direct.setdefault(key,[0,0])[0]+=1
                            if i==j+q:direct[key][1]+=1
                    groups=profiles(d,j,q)
                    self.assertEqual({(int(w[0]),residue(w[1:])):a for w,a in groups.items()},direct)
                    self.assertEqual(sum(a[0] for a in groups.values()),census(d)[j+q])
