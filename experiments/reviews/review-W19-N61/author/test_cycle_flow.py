import unittest
from fractions import Fraction as F
from itertools import product
from math import factorial
import cycle_flow as c
from backflow import backwards


def direct(z, w, p, q, n, target, cap):
    def potential(h):
        return min(target, sum(int(64*(1-F(1,2**i))) for i in range(1,h+1)))

    def enumerate_paths(j, h, cost, start):
        if j > n:
            total = (z+n*p)//q + start - h
            width = F(cap*c.UNIT*2**start, q)*(F(69315,100000)*(w-z)*(1+F(w,q))+12)
            count = 1 + width//2**(total+1)
            return max(0, target-cost-potential(start)+potential(h))*(count-count//3)
        k, r = divmod(z+j*p, q)
        x = F(69315*(r+w-z),100000*q)
        g = int(128*65536*sum((-x)**i/factorial(i) for i in range(6)))
        price = max(F(g,65536),64)
        return sum(enumerate_paths(j+1,H,cost+int(price*(1-F(1,2**H))),start)
                   for H in range(h+k-(z+(j-1)*p)//q))
    return sum(enumerate_paths(1,h,0,h) for h in range(6))


class Tests(unittest.TestCase):
    def test_unpruned_small_windows(self):
        for target in (31, 60, 80):
            args = (19,12,5,target,3)
            for z,w in c.cells(19,12,5):
                expected = direct(z,w,*args)
                self.assertEqual(expected,c.forward(z,w,*args))
                self.assertEqual(expected,backwards(z,w,*args))

    def test_signed_word_residues(self):
        for sign in (-1,1):
            for word in product((1,2,3),repeat=3):
                S = s = 0
                for a in word:
                    S = 3*S+2**s
                    s += a
                valid = []
                for x in range(1,2**(s+1),2):
                    y=x
                    for a in word:
                        y,r = divmod(3*y+sign,2**a)
                        if r or y%2==0:
                            break
                    else:
                        valid.append(x)
                self.assertEqual(len(valid),1)
                self.assertEqual((27*valid[0]+sign*S)%2**(s+1),2**s)

    def test_return_sign_and_nonreturn(self):
        for sign,start,k,returns in [(1,1,1,True),(-1,5,2,True),(-1,17,7,True),
                                     (1,3517347690354921331707,44,False)]:
            x=start
            s=S=0
            for _ in range(k):
                y=3*x+sign
                a=(y&-y).bit_length()-1
                x=y>>a
                S=3*S+2**s
                s+=a
            self.assertEqual(x*2**s,3**k*start+sign*S)
            self.assertEqual((2**s-3**k)*start==sign*S,returns)
            if returns:
                self.assertGreater(sign*(2**s-3**k),0)

    def test_height_indicator_without_pruning(self):
        for z,w in c.cells(19,12,5):
            def count(j,h,cost,start):
                if j==6:
                    s=(z+95)//12+start-h
                    width=F(3*c.UNIT*2**start,12)*(F(69315,100000)*(w-z)*(1+F(w,12))+12)
                    slots=1+width//2**(s+1)
                    return max(0,2-cost-min(2,start)+min(2,h))*(slots-slots//3)
                d=(z+j*19)//12-(z+(j-1)*19)//12
                return sum(count(j+1,H,cost+(H>0),start) for H in range(h+d))
            value=sum(count(1,h,0,h) for h in range(5))
            for counter in (c.forward,backwards):
                self.assertEqual(value,counter(z,w,19,12,5,2,3,True))
