"""Check the two endpoint sums on every interval using integer arithmetic."""
from pathlib import Path
from hashlib import sha256
from sys import argv

U,V=1<<46,10**6<<34
Q,C,N=8192,256,1<<20
K=1<<50

def windows():
    strides=sorted({3**j//(N*Q//C)+z for j in range(21) for z in range(2)})
    return [(k,h) for h in strides for k in range(C)]

def upper_16(x,y):
    a,b=0,1
    while b**16*y<x:
        b*=2
    while b-a>1:
        c=(a+b)//2
        if c**16*y<x:
            a=c
        else:
            b=c
    assert a**16*y<x<=b**16*y
    return b

def check(path,ref,new,target,start=0,stop=Q//2):
    assert 0<=start<stop<=Q//2
    assert len(ref)==len(new)==C//2 and min(ref)>0 and min(new)>0
    assert max(new)==10**7 and max(ref)==10**6
    assert 1000000<target<1040000
    def peak(p,k,h):
        return max(p[min(i%C,C-1-i%C)] for i in range(k,k+h+1))
    weights=[]
    for k,h in windows():
        x=peak(new,k,h)
        y=10*peak(ref,k,h)
        weights.append(upper_16(K**16*x**47,y**47))
    size=16*len(weights)
    assert Path(path).stat().st_size>=(stop*2*size)
    digest=sha256()
    worst=0
    with open(path,'rb') as src:
        src.seek(2*size*start)
        for u in range(start,stop):
            p=new[u*C//Q]
            a=target*p-1730*10**7
            assert a>0
            for end in range(2):
                row=src.read(size)
                digest.update(row)
                assert len(row)==size
                total=sum(int.from_bytes(row[j:j+16],'little')*coeff for j,coeff in zip(range(0,size,16),weights))
                assert total**16*(10**13)**47 <= (U*V*K)**16*a**47, (u,end)
                # Diagnostics only
                ratio=((total/(U*V*K))**(16/47)+.001730)*10**7/p
                if ratio>worst:worst,idx,side=ratio,u,end
    print('intervals',start,stop,'peak diagnostic',worst,idx,side,'certified <=',target,'/ 1e6')
    print('row sha256',digest.hexdigest())
