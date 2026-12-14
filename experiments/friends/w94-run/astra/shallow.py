"""Compare the actual pruning at depth 24 with a direct rational enumeration."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from fractions import Fraction as F
from audit import factor
surviving=[0]
for j in range(1,25):
    valid=[]
    for r in surviving:
        for x in (r,r+2**(j-1)):
            y=x
            k=0
            for _ in range(j):
                if y%2:
                    k+=1
                    y=(3*y+1)//2
                else:y//=2
            l=min(k,8)
            if factor(y%3**l,l)<=F(3**k,2**j)<=6:
                valid.append(x)
    surviving=valid
with TemporaryDirectory() as tmp:
    code=Path('interval.cpp').read_text().split('int main(')[0]
    src=Path(tmp)/'jobs.cpp'
    src.write_text(code+'''
int main(){
    bits=76;prep();Count c;c.visit(0,0,0,0,0,true);
    for(auto p:jobs)printf("%u\\n",unsigned(p.r));
}
''')
    exe=src.with_suffix('')
    run(['c++','-std=c++17','-pthread','-O2',str(src),'-o',str(exe)],check=True)
    result=run([str(exe)],check=True,text=True,capture_output=True)
    assert sorted(map(int,result.stdout.split()))==sorted(surviving)
print(len(surviving),'classes agree at depth 24')
