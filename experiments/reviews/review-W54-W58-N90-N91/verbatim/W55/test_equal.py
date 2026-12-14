from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
import unittest
from meeting import paths,certificates,walk

class TestEqual(unittest.TestCase):
    def test_first_witness_or_exact_counts(self):
        with TemporaryDirectory() as tmp:
            exe=Path(tmp)/'find'
            run(['c++','-std=c++17','-O3','meet_equal.cpp','-o',exe],check=True)
            lines=check_output([exe,'21'],text=True).splitlines()
        expected=[]
        for n,words in paths(21):
            if n<3:continue
            good={w.r for w,v,y in certificates(words) if w.a==v.a}
            expected.append([n,len(words),len(good),sum(z%8==3 for z in good)])
        self.assertEqual([list(map(int,line.split())) for line in lines],expected)
