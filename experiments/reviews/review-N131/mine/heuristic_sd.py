# Spread of the table sum if residues were independent uniform: sd/mean, to read the 3e-5 deviation.
from math import comb, sqrt
K=2**38; Q=2**20
def price(e,d,base): return max(0,min(Q,((16+8*d)*Q+e-2)//(e-1))-base)
for base,claim in ((8192,1347472347410049),(14336,1146305826124599)):
    m=v=0
    for k in range(28):
        d=min(2,27-k); c=comb(65,k)
        s1=sum(price(e,d,base) for e in range(31,4097)); s2=sum(price(e,d,base)**2 for e in range(31,4097))
        m+=c*s1/K; v+=c*(s2/K-(s1/K)**2)
    print('base',base,'mean',f'{m:.6e}','sd',f'{sqrt(v):.3e}','(claim-mean)/sd',(claim-m)/sqrt(v), 'expected hits', sum(comb(65,k) for k in range(28))*4066/K)
