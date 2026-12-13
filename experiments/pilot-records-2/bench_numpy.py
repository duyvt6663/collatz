import numpy as np, time
N=2_000_000
C=1_000_000
allmax=[]
t0=time.time()
ops=0
for lo in range(1,N,C):
    ns=np.arange(lo,min(lo+C,N),dtype=np.uint64)
    x=ns.copy(); peak=ns.copy()
    active=np.ones(ns.shape,dtype=bool)
    while True:
        active = x != 1
        if not active.any(): break
        xa=x[active]; pa=peak[active]
        odd=(xa & np.uint64(1)) != 0
        # check overflow
        if np.any((xa > np.uint64(0xFFFFFFFFFFFFFFFF)//np.uint64(3)) & odd):
            raise SystemExit('overflow')
        xa = np.where(odd, xa*np.uint64(3)+np.uint64(1), xa>>np.uint64(1))
        pa = np.maximum(pa, xa)
        x[active]=xa; peak[active]=pa
        ops += xa.size
    allmax.append(peak.max())
    print(lo, 'elapsed',time.time()-t0,'ops',ops, flush=True)
print('peak',max(allmax),'elapsed',time.time()-t0,'ops',ops, 'ops/s',ops/(time.time()-t0))
