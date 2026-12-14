# Independent term table for the replay's grid: floor(2^64 r / P) >> shift, r = least residue of
# 3^i * 2^(-1-t) mod P with P = 3^65 and t = 2(i+1)-k elapsed time (k ones among reverse gaps 0..i).
# Written from the N131 formula, not from replay.cpp's halving loop.
import sys
n=int(sys.argv[1]); shift=int(sys.argv[2])
P=3**65
def grid(r): return ((r<<64)//P)>>shift
inv2=pow(2,-1,P)
out=[str(grid((P-1)//2))]
for i in range(n):
    row=[]
    for k in range(i+2):
        t=2*(i+1)-k
        r=(3**i*pow(inv2,1+t,P))%P
        row.append(str(grid(r)))
    out.append(' '.join(row))
print('\n'.join(out))
