"""Cross-check: the published certificate's rigorous upper bound at each endpoint must dominate
the exact endpoint norm computed independently (tp.c). Reads the replayed rows in floating point.
usage: python3 -I crosscheck.py <verified.bin> <sweep_endpoints.tsv> <potential_new.txt> <potential_ref.txt>"""
import numpy as np, sys
rows_path=sys.argv[1]
new=[int(x) for x in open(sys.argv[3]).read().split()]
ref=[int(x) for x in open(sys.argv[4]).read().split()]
Q,C,N=8192,256,1<<20
U,V=float(1<<46),float(10**6<<34)
strides=sorted({3**j//(N*Q//C)+z for j in range(21) for z in range(2)})
def peak(p,k,h): return max(p[min(i%C,C-1-i%C)] for i in range(k,k+h+1))
w=np.array([(peak(new,k,h)/(10*peak(ref,k,h)))**(47/16) for h in strides for k in range(C)])
nrow=len(w); assert nrow==2816
raw=np.fromfile(rows_path,dtype='<u8'); assert raw.size==4096*2*nrow*2
vals=raw[0::2].astype(np.float64)+raw[1::2].astype(np.float64)*2.0**64
vals=vals.reshape(4096,2,nrow)
bound=((vals*w).sum(axis=2)/(U*V))**(16/47)          # published upper bound on the endpoint norm
mine=np.array([[float(x) for x in l.split('\t')[1:3]] for l in open(sys.argv[2]) if l.strip()])
gap=bound-mine
print('endpoints compared:',gap.size)
print('published bound below independent exact value at',int((gap<0).sum()),'endpoints')
print('gap published-minus-independent: min %.3e  median %.3e  max %.3e'%(gap.min(),np.median(gap),gap.max()))
i=np.unravel_index(np.argmin(gap),gap.shape); print('smallest gap at interval',i[0],'side',i[1],'published',bound[i],'independent',mine[i])
rel=gap/mine; print('relative gap: min %.3e  median %.3e  max %.3e'%(rel.min(),np.median(rel),rel.max()))
pc=np.array([new[u*C//Q]/1e7 for u in range(4096)])
pub_ratio=(bound+0.00173)/pc[:,None]; my_ratio=(mine+0.00173)/pc[:,None]
j=np.unravel_index(np.argmax(pub_ratio),pub_ratio.shape); k=np.unravel_index(np.argmax(my_ratio),my_ratio.shape)
print('published worst ratio %.10f at interval %d side %d'%(pub_ratio[j],j[0],j[1]))
print('independent worst ratio %.10f at interval %d side %d'%(my_ratio[k],k[0],k[1]))
print('published ratio at interval 0 side 0: %.10f ; independent there: %.10f'%(pub_ratio[0,0],my_ratio[0,0]))
print('independent ratio at interval 3209 side 1: %.10f'%my_ratio[3209,1])
