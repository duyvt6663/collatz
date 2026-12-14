from pathlib import Path
from subprocess import check_output,run
from tempfile import TemporaryDirectory
from unittest import TestCase
from test_jump import brute

def heights():
    return ' '.join(str((3**a).bit_length()-1) for a in range(1025))

class TestCensus(TestCase):
    def test_all_transitions_and_runners_up(self):
        stop=1<<15
        with TemporaryDirectory() as d:
            exe=Path(d)/'census'
            run(['c++','-std=c++17','jump_scan.cpp','-o',exe],check=True)
            out=check_output([exe,str(stop)],text=True,input=heights())
        times=[0]+[brute(z,3,1024) for z in range(1,stop+1)]
        expected=[]
        x=1
        for y in range(2,stop+1):
            t=times[x]
            if times[y]>t:
                others=times[:x]+[0]+times[x+1:y]
                s=max(others)
                expected.append([x,y,t,s,others.index(s),times[:y].count(t)])
                x=y
        self.assertEqual([list(map(int,line.split())) for line in out.splitlines()],expected)
