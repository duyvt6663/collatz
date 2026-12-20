"""Independent recomputation of the W616 interpolation allowance from the actual numerators.
allowance = pi^2/(2 Q^2) * sum_j p^j (1-p)^(20-j) (sum z^2)^(15/47) (N sum z^4)^(16/47), z=(F-mean F)/N per count."""
import numpy as np
from fractions import Fraction as Fr
from math import pi
M=20; N=1<<M; Q=8192
x=np.arange(N,dtype=np.uint64); y=x.copy(); cnt=np.zeros(N,dtype=np.int64)
for _ in range(M):
    odd=(y&np.uint64(1)).astype(bool)
    y=np.where(odd,(np.uint64(3)*y+np.uint64(1))>>np.uint64(1),y>>np.uint64(1)); cnt+=odd
p3=np.array([3**j for j in range(M+1)],dtype=np.uint64)
F=((y<<np.uint64(M))-p3[cnt]*x)
tot=0.0; exact_tot=Fr(0)
for j in range(M+1):
    Fj=[int(v) for v in F[cnt==j]]
    h=len(Fj); s1=sum(Fj)
    # exact centred moments with integer arithmetic: sum (h F - s1)^k
    c2=sum((h*f-s1)**2 for f in Fj); c4=sum((h*f-s1)**4 for f in Fj)
    s2=c2/(h*N)**2; s4=c4/(h*N)**4
    term=(0.63**j)*(0.37**(M-j))*(s2**(15/47))*((N*s4)**(16/47))
    tot+=term
val=pi**2/(2*Q**2)*tot
print('interpolation allowance recomputed:',val,' published upper bound .001730, margin',0.00173-val)
