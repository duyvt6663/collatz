
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as F
getcontext().prec = 110
ln2, ln3 = Dm(2).ln(), Dm(3).ln()
alpha = ln3/ln2
P, Q = 217976794617, 137528045312
a, b = 1193652440098, 753110839881
p0, q0 = 114208327604, 72057431991
U60 = Dm(2)**60
delta = P*ln2 - Q*ln3
A = Q/(3*delta*U60)
G = 1/(2*ln2) + Dm(1)/Q
out = {}
out['delta'] = delta
out['A'] = A
out['G'] = G
out['12delta'] = 12*delta
for Fd in (565835263630, 0):
    U = (Dm(70) - Dm(Fd)/Q)/984
    out['U_F=%d'%Fd] = U
    out['coef_lower_F=%d'%Fd] = A*(G-U)
    out['coef_upper_e12d_F=%d'%Fd] = A*(G-U)*(12*delta).exp()
    out['coef_upper_1/(1-12d)_F=%d'%Fd] = A*(G-U)/(1-12*delta)
out['A(G-1/4)'] = A*(G-Dm(1)/4)
out['2075/A'] = 2075/A
out['G-2075/A'] = G - 2075/A
out['A*G (U=0 ceiling)'] = A*G
# pure deficit term
out['F/Q'] = Dm(565835263630)/Q
for k,v in out.items(): print(f'{k:32s} {str(v)[:30]}')

# ---------- witness, independent construction by 2-adic lifting on the T map ----------
import math
B = 2075 * 2**60
# required exponents a_j = s_j - s_{j-1}, s_j = floor(j*log2 3)
s = [ (3**j).bit_length()-1 for j in range(45)]
aj = [s[j]-s[j-1] for j in range(1,45)]
par = []
for x in aj:
    par += [1] + [0]*(x-1)
par += [1]  # endpoint after 44 transitions is odd
m = len(par)
def Tpar(n, k):
    v=[]
    for _ in range(k):
        v.append(n&1)
        n = (3*n+1)//2 if n&1 else n//2
    return v
r = 0
for k in range(1, m+1):
    # choose bit k-1 so that parity prefix of length k matches
    for bit in (0,1):
        c = r | (bit<<(k-1))
        if Tpar(c, k) == par[:k]:
            r = c; break
    else: raise SystemExit('lift failed')
n0 = B + ((r - B) % 2**m)
print('modulus bits', m, 'start', n0, 'matches W11', n0 == 3517347690354921331707)
x = n0; xs=[]
for j in range(500):
    xs.append(x)
    y = 3*x+1
    while y%2==0: y//=2
    x = y
mean44 = sum(F(B, v) for v in xs[:44])/44
print('mean B/x first 44 inputs', float(mean44), 'max x/B in 0..44', float(F(max(xs[:45]),B)), 'min x/n0', min(xs[:45])==n0)
first_below = next(j for j,v in enumerate(xs) if v < B)
print('first index below B', first_below)
# heights relative to n0
print('log2 x/n0 over 0..44: max', max(math.log2(v/n0) for v in xs[:45]))

# ---------- surviving ratios in the raw strip ----------
e1 = p0 - q0*alpha; e2 = P - Q*alpha
print('e1', str(e1)[:12], 'e2', str(e2)[:12], 'det', q0*P - Q*p0)
def survivors(c):
    res=[]
    thr = 1/(3*Dm(c)*U60)
    for mm in range(-400, 401):
        for nn in range(-400, 401):
            K = mm*q0 + nn*Q; L = mm*p0 + nn*P
            if not (0 < K < b+Q): continue
            Dv = L*ln2 - K*ln3
            if 0 < Dv < K*thr:
                res.append((K,L,L*Q-K*P, mm, nn))
    return sorted(res)
for c in (28955, 2075, 2048):
    sv = survivors(c)
    nonPQ = [t for t in sv if t[2] != 0]
    print('cutoff', c, 'survivors', len(sv), 'off P/Q line', len(nonPQ))
    print('   smallest K:', [(t[0], t[1], 'LQ-KP=%d'%t[2]) for t in sv[:4]])
    if c==2075:
        print('   W11 pair present:', any(t[0]==759697658551 and t[1]==1204092300689 for t in sv))
        print('   max LQ-KP among survivors', max(t[2] for t in sv), 'coeff range m', min(t[3] for t in sv), max(t[3] for t in sv), 'n', min(t[4] for t in sv), max(t[4] for t in sv))
        print('   min L/K - P/Q >=0 for all:', all(t[2]>=0 for t in sv))
        globalThis_sv = sv
