from subprocess import run
import unittest
class Interval(unittest.TestCase):
    def test_small_cases_agree_with_direct_iteration(self):
        for bits in [8,13,17,20]:
            low=2**(bits-4)
            best=0
            for x in range(low,2**bits):
                y=x
                for j in range(150):
                    y=(3*y+1)//2 if y%2 else y//2
                    if y<x or y>6*x:break
                    best=max(best,j+1)
            line=run(['./interval',str(bits)],capture_output=True,check=True,text=True).stdout
            self.assertEqual(int(line.split()[1]),best)
if __name__=='__main__':unittest.main()
