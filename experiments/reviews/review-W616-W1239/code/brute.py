"""Brute-force cross-check of tp.c: build every numerator F from the actual shortcut dynamics
(F = 2^20 T^20(x) - 3^j x over all residues x mod 2^20), then sum the phases directly."""
import numpy as np, subprocess, sys
M=20; N=1<<M; Q=8192; p=0.63
x=np.arange(N,dtype=np.uint64)
y=x.copy(); cnt=np.zeros(N,dtype=np.int64)
for _ in range(M):
    odd=(y&np.uint64(1)).astype(bool)
    y=np.where(odd,(np.uint64(3)*y+np.uint64(1))>>np.uint64(1),y>>np.uint64(1))
    cnt+=odd
p3=np.array([3**j for j in range(M+1)],dtype=np.uint64)
F=(y<<np.uint64(M))-p3[cnt]*x          # exact: below 2^52
assert (F.astype(object)>=0).all()
# word-formula check on a sample: F = sum 2^b 3^(j-a)
rng=np.random.default_rng(1)
for xi in rng.integers(0,N,200):
    v=int(xi); bits=[]
    for _ in range(M):
        bits.append(v&1); v=(3*v+1)//2 if v&1 else v//2
    j=sum(bits); a=0; Fw=0
    for b,bit in enumerate(bits):
        if bit: a+=1; Fw+=2**b*3**(j-a)
    assert Fw==int(F[xi]), (xi,Fw,int(F[xi]))
# distinct F mod N within each count
for j in range(M+1):
    sel=F[cnt==j]&np.uint64(N-1)
    assert len(np.unique(sel))==len(sel)
print('numerators built; word formula and injectivity per count verified')
mask=np.uint64(N*Q-1)
worst=0
probes=[(0,[0,1,12345,777777,N-1]),(1,[0,5,999999]),(3209,[0,3,424242,N-2]),(4096,[1,65536,1000001])]
for u,ls in probes:
    out=subprocess.run(['./tp','potential_new.txt','probe',str(u)]+[str(l) for l in ls],capture_output=True,text=True,check=True).stdout.split('\n')
    got={}
    for line in out:
        if line.strip():
            uu,l,j,re,im=line.split(); got[(int(l),int(j))]=complex(float(re),float(im))
    for l in ls:
        k=np.uint64(l*Q+u)
        red=(k*F)&mask                    # wraps mod 2^64; low 33 bits exact
        ang=2*np.pi*red.astype(np.float64)/(N*Q)
        z=np.cos(ang)+1j*np.sin(ang)
        for j in range(M+1):
            val=p**j*(1-p)**(M-j)*z[cnt==j].sum()
            d=abs(val-got[(l,j)]); worst=max(worst,d)
print('largest |recursion - brute force| over',sum(len(ls) for _,ls in probes)*(M+1),'entries:',worst)
