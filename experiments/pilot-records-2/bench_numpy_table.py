import numpy as np, time
C=500_000
N=4_000_000
CH=1_000_000
U1=np.uint64(1); U3=np.uint64(3)
t0=time.time()
# precompute peaks small via direct vector chunks
ftab=np.empty(C,dtype=np.uint64)
ops=0
for lo in range(0,C,CH):
    ns=np.arange(max(1,lo),min(lo+CH,C),dtype=np.uint64)
    x=ns.copy(); peak=ns.copy()
    while True:
        active=x!=U1
        if not active.any(): break
        xa=x[active]; pa=peak[active]
        odd=(xa&U1)!=0
        if np.any((xa>np.uint64(0xFFFFFFFFFFFFFFFF)//U3)&odd): raise SystemExit('overflow')
        xa=np.where(odd,xa*U3+U1,xa>>U1)
        pa=np.maximum(pa,xa)
        x[active]=xa; peak[active]=pa
        ops+=xa.size
    ftab[lo:lo+len(ns)]=peak
print('precompute',time.time()-t0,'ops',ops,flush=True)
# process rest
t1=time.time(); peak_global=0; ops2=0
for lo in range(C,N,CH):
    ns=np.arange(lo,min(lo+CH,N),dtype=np.uint64)
    x=ns.copy(); peak=ns.copy()
    while True:
        active=x>=np.uint64(C)
        if not active.any(): break
        xa=x[active]; pa=peak[active]
        odd=(xa&U1)!=0
        if np.any((xa>np.uint64(0xFFFFFFFFFFFFFFFF)//U3)&odd): raise SystemExit('overflow')
        xa=np.where(odd,xa*U3+U1,xa>>U1)
        pa=np.maximum(pa,xa)
        x[active]=xa; peak[active]=pa
        ops2+=xa.size
    peak=np.maximum(peak, ftab[x])
    peak_global=max(peak_global,int(peak.max()))
print('main',time.time()-t1,'ops',ops2,'total',time.time()-t0,'ops/s', (ops+ops2)/(time.time()-t0),'peak',peak_global)
