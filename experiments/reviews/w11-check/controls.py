
from fractions import Fraction as F
from decimal import Decimal as Dm, getcontext
import math
getcontext().prec = 60
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
def odd_cycle(x0, sign):
    xs=[x0]; L=0; x=x0
    while True:
        y=3*x+sign; a=0
        while y%2==0: y//=2; a+=1
        L+=a; x=y
        if x==x0: break
        xs.append(x)
    return xs, L
print('--- small known cycles ---')
for sign, x0 in ((1,1),(-1,1),(-1,5),(-1,17)):
    xs,L = odd_cycle(x0, sign); K=len(xs); M=min(xs)
    D = L*ln2 - K*ln3
    meanMx = sum(Dm(M)/x for x in xs)/K
    bound = abs(K/(3*D))*meanMx
    print(f'3n{"+" if sign>0 else "-"}1 cycle min {M}: K={K} L={L} D={float(D):+.5f} mean(M/x)={float(meanMx):.4f}  K*mean/(3|D|)={float(bound):.3f}  (refutes scale-free mean(M/x)<=0.0469: {meanMx>Dm("0.0469")})')
print('--- balanced (Christoffel) rational cycles of 3x+1 on ratios above log2 3 ---')
for L,K in ((2,1),(8,5),(65,41),(485,306),(1054,665),(24727,15601)):
    if 2**L <= 3**K: print(L,K,'below log2 3, skip'); continue
    a = [((i+1)*L)//K - (i*L)//K for i in range(K)]
    A=0; num=0
    for j in range(K):
        num += 3**(K-1-j) * 2**A; A += a[j]
    y = F(num, 2**L - 3**K)
    ys=[y]
    for i in range(K-1):
        y = (3*y+1)/2**a[i]; ys.append(y)
    assert (3*ys[-1]+1)/2**a[-1] == ys[0]
    M = min(ys)
    D = L*ln2 - K*ln3
    meanMy = sum(Dm(M.numerator*y.denominator)/Dm(M.denominator*y.numerator) for y in ys)/K
    Mdec = Dm(M.numerator)/Dm(M.denominator)
    pred = K/(3*D)*meanMy
    print(f'L/K={L}/{K}: rational min y={float(Mdec):.6g}, mean(M/y)={float(meanMy):.5f} (1/(2ln2)={1/(2*math.log(2)):.5f}), K*mean/(3D)={float(pred):.6g}, ratio min/pred={float(Mdec/pred):.6f}, max height log2(maxy/M)={math.log2(float(max(ys)/M)):.3f}')
