from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from functools import lru_cache

@lru_cache(None)
def factor(y,k):
    best=F(1)
    if not k:return best
    for j in range(1,2*k+1):
        z=(2**j*y-1)
        if z%3==0:
            best=max(best,F(3,2**j)*factor(z//3%3**(k-1),k-1))
    return best

Q=1<<22
B=2075<<60
with TemporaryDirectory() as tmp:
    src=Path(tmp)/'a.cpp'
    src.write_text(Path('interval.cpp').read_text().split('#include <vector>')[0]+r'''
int main(){
    bits=76;prep();
    for(int k=0;k<=8;k++)for(int i=0;i<m[k];i++)printf("%llu\n",(unsigned long long)f[k][i]);
    for(auto x:child)printf("%d %d\n",x[0],x[1]);
    for(int j=0;j<=76;j++)for(int k=0;k<=j;k++)printf("%llu\n",(unsigned long long)rat[j][k]);
}
''')
    exe=src.with_suffix('')
    run(['c++','-std=c++17','-O2',str(src),'-o',str(exe)],check=True)
    lines=iter(run([str(exe)],check=True,text=True,capture_output=True).stdout.splitlines())
    for k in range(9):
        for i in range(3**k):
            assert 1<=F(int(next(lines)),Q)<=factor(i,k)<=F(3,2)**k
    for i in range(3**8):
        e,o=map(int,next(lines).split())
        assert 2*e%6561==i and 2*o%6561==(3*i+1)%6561
    for j in range(77):
        for k in range(j+1):
            upper=F(int(next(lines)),Q)
            ratio=F(3**k,2**j)
            if ratio>6:assert not upper
            else:assert upper>ratio/(1-F(j,3*B))
    assert not list(lines)
assert 100*3**76<2**128 and (2**76+1)*F(3,2)**76<2**128
assert 16*B<2**76 and 16*B*Q*F(3,2)**8<2**128
print('factor, child, ratio and size checks passed')
