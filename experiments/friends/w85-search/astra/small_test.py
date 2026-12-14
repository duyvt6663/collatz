"""Check 20-bit restriction of fast.cpp without using its recurrence for the prefix cut."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

@lru_cache(None)
def boost(r,k):
    if not k:return F(1)
    v=F(1)
    for i in range(1,2*k+1):
        z=(r<<i)-1
        if z%3==0:
            v=max(v,F(3,1<<i)*boost((z//3)%(3**(k-1)),k-1))
    return v

def count(h):
    # Reconstruct each surviving prefix from its two possible low-bit representatives.
    allowed=[0]
    for depth in range(1,h+1):
        keep=[]
        for x in [r+(b<<(depth-1)) for r in allowed for b in [0,1] if r or b]:
            y=x
            bottom=F(1)
            top=F(10000,5488)
            total=odds=0
            for j in range(depth+1):
                k=min(odds,8)
                w=F(1<<j,3**odds)
                bottom=max(bottom,w*boost(y%3**k,k))
                if j==depth:break
                if y%2:
                    total+=w
                    odds+=1
                    top=min(top,total*10000/(5488*odds))
                    y=(3*y+1)//2
                else:y//=2
            if bottom<=top:keep.append(x)
        allowed=keep
    return len(allowed)

if __name__=='__main__':
    h=20
    result=count(h)
    with tempfile.TemporaryDirectory() as tmp:
        cpp=Path(tmp)/'shallow.cpp'
        cpp.write_text(Path('fast.cpp').read_text().replace('H=72,','H=20,'))
        exe=Path(tmp)/'check'
        subprocess.run(['c++','-O2','-std=c++17',str(cpp),'-o',str(exe)],check=True)
        for workers in ['1','4']:
            p=subprocess.run([str(exe),workers],capture_output=True,text=True)
            print('workers',workers,p.stdout.strip(),'rational model',result)
            assert p.returncode==1 and int(p.stdout.split()[-1])==result>0
