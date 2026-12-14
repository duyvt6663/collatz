"""Independent rational checks of the predecessor table and of the final threshold."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from small_test import boost

Q=2**30
C=2075
T=5488
B=C*Q**2
with TemporaryDirectory() as d:
    # Use precisely the tables in the search.
    cpp=Path(d)/'tables.cpp'
    cpp.write_text(Path('fast.cpp').read_text().split('struct Worker')[0]+'''
int main(){
    prepare();
    for (int k=0;k<=8;k++)
        for(int i=0;i<int(power[k]);i++)
            cout<<k<<" "<<i<<" "<<small[k][i]<<"\\n";
    for(auto x:table)
        cout<<x.factor<<" "<<x.child[0]<<" "<<x.child[1]<<"\\n";
}
''')
    exe=Path(d)/'tables'
    run(['c++','-O2','-std=c++17',str(cpp),'-o',str(exe)],check=True)
    lines=iter(run([str(exe)],capture_output=True,text=True,check=True).stdout.splitlines())
    for k in range(9):
        for r in range(3**k):
            i,j,f=map(int,next(lines).split())
            assert (i,j)==(k,r)
            assert 1<=F(f,Q)<=boost(r,k)<=F(3,2)**k
    m=3**8
    for r in range(m):
        f,e,o=map(int,next(lines).split())
        assert 1<=F(f,Q)<=boost(r,8)
        assert 2*e%m==r and 2*o%m==(3*r+1)%m
    assert not list(lines)
print('all factors and both child maps passed')
assert 72*3+148*2==512
assert 512*Q*C*10000<2**64
assert 2*C*Q*T*220<2**64
assert 3**73<2**128
assert (2*B+1)*F(3,2)**72<2**128
print('global size bounds passed')
