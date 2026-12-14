import unittest
from interrupted import forward, normalized, step, check


class Tests(unittest.TestCase):
    def test_two_methods_agree_with_exhaustion_for_both_signs(self):
        for sign in (1,-1):
            for B,C in [(60,100),(700,700),(2075,3781)]:
                for n in (5,7,10):
                    expected=set()
                    for x in range(B|1,2*C,2):
                        seq=[x]
                        while len(seq)<n:
                            seq.append(step(seq[-1],sign))
                        for j in range(1,n-1):
                            low=seq[:j]+seq[j+1:]
                            if max(B,max(low)//2+1)<=min(C,min(low),seq[j]//2):
                                expected.add((j,x,seq[-1]))
                    for fn in (forward, normalized):
                        got=[(j,x+i*u,y+i*v) for j,x,y,u,v,count in fn(B,C,n,sign)
                             for i in range(count)]
                        self.assertEqual(len(got),len(set(got)))
                        self.assertEqual(set(got),expected)

    def test_every_listed_endpoint_descends_by_both_checks(self):
        B=2075<<60
        for n,c,total,worst in [(38,3781,2592044,197),(41,44247,2710620,246)]:
            self.assertEqual(check(B,c<<60,n)[:2],(total,worst))
            seen=peak=0
            for j,first,last,inc,stride,num in normalized(B,c<<60,n):
                seen+=num
                for endpoint in range(last,last+stride*num,stride):
                    y=endpoint
                    for k in range(worst):
                        y=(3*y+1)//2
                        while y%2==0:
                            y//=2
                        if y<B:
                            peak=max(peak,k+1)
                            break
                    else: self.fail("surviving endpoint")
            self.assertEqual((seen,peak),(total,worst))
