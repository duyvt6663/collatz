"""Small direct checks of the residue inequality and the sign test."""
import subprocess
from certificate import w, HERE, SCALE as S

def step(x,sign):
    y=3*x+sign
    a=(y&-y).bit_length()-1
    return a,y>>a

def controls():
    for sign,M,K in [(1,1,1),(-1,1,1),(-1,5,2),(-1,17,7)]:
        x=M
        L=0
        for j in range(K):
            a,x=step(x,sign)
            L+=a
            assert x>=M and (x==M)==(j==K-1)
        assert sign*(2**L-3**K)>0
        print(sign,M,K,L)

def signed_residues():
    """Check the scaled congruence directly on real 49-step paths."""
    from fractions import Fraction as F
    n=49
    _,_,p,q,*_=w.ROWS[0]
    inv=pow(3,-1,2**128)
    checked=0
    for sign in (-1,1):
        for k in range(500):
            x=(2075<<60)+2*k+1
            y=x
            z=k*q//500
            f=[(z+j*p)//q for j in range(n+1)]
            s=[0]
            for j in range(n):
                a,y=step(y,sign)
                s.append(s[-1]+a)
            h0=max(a-j for a,j in zip(s,f))
            H=f[n]+h0-s[n]
            if h0+f[n]+1>128 or H>=40: continue
            value=F(x<<40,1<<(f[n]+1+h0))+2**(39-H)
            for j in range(n):
                power=pow(inv,j+1,2**128)
                value+=sign*((power<<40)>>(f[n]+1+h0-s[j]))
            assert (-sign*value)%2**(40-H)<n
            checked+=1
    print('Signed scaled residue checks',checked)
    assert checked>=900


def toy(n):
    # A toy size interval per cell, given directly in the normalized units
    # of count.cpp. Only the word count is tested, no phase theorem assumed.
    _,_,p,q,*_=w.ROWS[0]
    T=550*(n+1)
    slope=800
    top=(T-1)//slope
    data=[n,T,900,slope,top,S]
    w.S=S
    w.floor_cost.cache_clear()
    exact=[]
    for z,r in w.cells(p,q,n):
        f=[(z+j*p)//q for j in range(n+1)]
        unit=1<<(40-f[n]-1)
        # Vary interval lengths and locations, including tiny intervals.
        lo=(1<<(f[n]-1))+17+(z%31)
        hi=lo+16+z%min(300,1<<(f[n]-2))
        data.extend([f[n],lo*unit,hi*unit,r-z])
        costs=[]
        for j,k in enumerate(f):
            c=[w.floor_cost((z+j*p)%q+r-z,q,h,1) for h in range(16)]
            data.extend([k]+c)
            costs.append(c)
        total=0
        for h in range(top+1):
            # Actual odd integers, no residue pruning and no division by 3 filter.
            for x in range((lo<<h)|1,(hi<<h)+1,2):
                y=x
                H=h
                c=costs[0][h]+h*slope
                for i in range(n):
                    a,y=step(y,1)
                    H+=f[i+1]-f[i]-a
                    if H<0: break
                    c+=costs[i+1][H]
                else:
                    total+=max(0,T-c+min(T,H*slope))
        exact.append(total)
    output=subprocess.check_output([str(HERE/'count')],text=True,
                                   input=' '.join(map(str,data))+'\n')
    upper=[int(row.split()[-1]) for row in output.splitlines()]
    assert len(upper)==n+1 and all(a<=b for a,b in zip(exact,upper))
    print(n,'odd starts, exact deficit',sum(exact),'upper',sum(upper))
    return sum(exact)

if __name__=='__main__':
    assert __debug__
    controls()
    signed_residues()
    assert sum(toy(n) for n in range(5,12))>0
