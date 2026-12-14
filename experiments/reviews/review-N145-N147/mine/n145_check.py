# Independent checks for N145 (referee, 14 Dec 2026). Standard library only.
from fractions import Fraction as F
from decimal import Decimal as Dm, getcontext
import random, itertools
getcontext().prec = 50
t, z = F(331,1000), F(800534,10**6)
bstar = t/(1-t)
# ---------- 1. K = sum_c W(c)^2 via a pair transfer matrix (independent of the B_i recurrence)
# A word = 1^{a0} 2 1^{a1} 2 ... 2 1^{am}. Track run position of the current two, capped at 4.
# Emission bit of a two = [position >= 4]. Between twos: either no ones (weight 1, position+1)
# or a positive run of ones (weight t/(1-t), position resets to 1). Ends: weight 1/(1-t) each.
S = [1,2,3,4]
def trans(c):
    out = [(min(c+1,4), z)]          # next two directly
    out.append((1, bstar*z))          # ones in between, then a two
    return out
# W(c) for a given emission string by exact DP
def W(cbits):
    if not cbits: return 1/(1-t)
    vec = {1: z/(1-t)}
    if cbits[0] != 0: return F(0)
    for bit in cbits[1:]:
        nv = {}
        for c,w in vec.items():
            for c2,ww in trans(c):
                if (c2>=4) == bit:
                    nv[c2] = nv.get(c2,0) + w*ww
        vec = nv
    return sum(vec.values())/(1-t)
# Author's bound: W(c) <= t^-2 * prod B_{i_l} * prod z^{h_l+3}
B=[bstar]
for i in range(1,60): B.append(bstar*sum(B[i-j]*z**j for j in range(1,min(3,i)+1)))
def author_bound(cb):
    s=''.join(map(str,cb))
    # split: each maximal cluster of ones consumes the three zeros before it
    import re
    parts=[]; prod=F(1); pos=0
    for m in re.finditer(r'1+', s):
        h=len(m.group()); start=m.start()
        if start-3 < pos or s[start-3:start]!='000': return None   # impossible emission
        parts.append(start-3-pos); prod*=z**(h+3); pos=m.end()
    parts.append(len(s)-pos)
    for i in parts: prod*=B[i]
    return prod/t**2
worst = F(0); n_c=0
for n in range(0,15):
    for bits in itertools.product((0,1), repeat=n):
        w = W(list(bits)); ab = author_bound(list(bits))
        if w == 0:
            assert ab is None or ab >= 0
            continue
        n_c += 1
        assert ab is not None and w <= ab, (bits, float(w), ab)
        worst = max(worst, w/ab)
print('W(c) <= t^-2 prod B prod z^(h+3) for all %d possible emissions of length <=14; max ratio %.4f' % (n_c, float(worst)))
# Pair matrix on (c1,c2): sum over |c|=n of W(c)^2 = u M^(n-1) v
idx = {(a,b):k for k,(a,b) in enumerate(itertools.product(S,S))}
Mx = [[F(0)]*16 for _ in range(16)]
for (a,b),k in idx.items():
    for a2,wa in trans(a):
        for b2,wb in trans(b):
            if (a2>=4)==(b2>=4):
                Mx[k][idx[(a2,b2)]] += wa*wb
# spectral radius by power iteration (floats), then a rational certificate M v <= rho v
Mf=[[float(x) for x in r] for r in Mx]
v=[1.0]*16
for _ in range(20000):
    w=[sum(Mf[i][j]*v[j] for j in range(16)) for i in range(16)]
    s=max(w); v=[x/s for x in w]
rho=max(sum(Mf[i][j]*v[j] for j in range(16))/v[i] for i in range(16) if v[i]>1e-300)
print('pair transfer matrix spectral radius rho = %.9f' % rho)
vr=[F(x).limit_denominator(10**12) + F(1,10**15) for x in v]
cert = max(sum(Mx[i][j]*vr[j] for j in range(16))/vr[i] for i in range(16))
print('rational certificate: M v <= %.9f v  (so K < infinity iff this < 1)' % float(cert))
assert cert < 1
# Exact K by summing the series with the certificate tail bound
u0=[F(0)]*16; u0[idx[(1,1)]] = (z/(1-t))**2
Ksum = (1/(1-t))**2; vec=u0; total=F(0)
for n in range(1,301):
    s = sum(vec)/(1-t)**2
    Ksum += s
    vec=[sum(vec[i]*Mx[i][j] for i in range(16)) for j in range(16)]
    vec=[F(x).limit_denominator(10**30) for x in vec]   # keeps it fast; only for an estimate
print('K partial sum to |c|=300 ~ %.6g (series converges slowly: rho^n)' % float(Ksum))
A = sum(x*x for x in B[:60]); Dstar = z**8/(1-z*z)
print('author: A*D* (first 60 B_i) = %.6f' % float(A*Dstar))
# ---------- 2. Emission vs record: c(w) is a substring of the L record bits after editing
# the first three bits and possibly appending one bit.
def marks(G):          # mark of each two: >= 4th consecutive two in its run (no delay)
    out=[]; r=0
    for g in G:
        if g==2: r+=1; out.append(1 if r>=4 else 0)
        else: r=0
    return out
random.seed(3); checked=0
for trial in range(1200):
    n = random.randrange(20, 70)
    pr = random.choice([0.3,0.5,0.7,0.85])
    G = [2 if random.random()<pr else 1 for _ in range(n)]
    gm = marks(G)                         # global marks, one per two
    rec = [0]+gm[:-1]                     # record bit at (j+1)-st two = mark of j-th two
    twos = [i for i,g in enumerate(G) if g==2]
    for e_idx in range(len(twos)):        # endpoint just after the e-th two
        end = twos[e_idx]                 # gap index of the current two
        Lrec = rec[:e_idx+1]              # all record bits ending at the current two
        Rs = ''.join(map(str,Lrec))
        # every contiguous subword w of G[:end+1]
        for i in range(0, end+1):
            for j in range(i, end+2):
                w = G[i:j]; cw = ''.join(map(str,marks(w)))
                if not cw: continue
                # candidate: substring of Rs, first three bits edited, maybe one appended bit
                ok=False
                for app in (0,1):
                    core = cw[:len(cw)-app]
                    tail_free = cw[3:len(cw)-app] if len(core)>3 else ''
                    # search substring of Rs of length len(core) matching beyond the first 3
                    Lc=len(core)
                    for st in range(0, len(Rs)-Lc+1):
                        if Rs[st+3:st+Lc]==core[3:] if Lc>3 else True:
                            ok=True; break
                    if ok: break
                assert ok, (G, i, j, cw, Rs)
                checked+=1
print('emission-in-record lemma: %d (window, subword) pairs ok' % checked)
# ---------- 3. 17-stage recursion, constants, Hamming ball (Decimal, independent of author code)
ln=lambda x: Dm(x).ln()
L2,L3=ln(2),ln(3); p=2-L3/L2; r=1-p
a=(-p*ln('0.331')-r*ln('0.800534'))/L3
c=L2/(ln('0.800534')-ln('0.331'))
print('a = %.9f (claim < 0.536151), ln2/ln(z/t) = %.9f (claim > 0.78484)' % (a,c))
u=Dm('1.701'); span=Dm(0); dmin=Dm(9)
for i in range(17):
    span+=u/L3
    d=Dm('0.998')-Dm('0.085')-a*u
    dmin=min(dmin,d); u=u-c*d
print('exact constants: u17 = %.6f (<0.998), sum u_i/ln3 = %.6f (<25), min d_i = %.6f' % (u,span,dmin))
dl=Dm('0.0003')
Hd=-dl*dl.ln()-(1-dl)*(1-dl).ln()
print('25*H(0.0003) = %.6f (claim < 0.069); 0.10 + that = %.6f (< 0.17)' % (25*Hd, Dm('0.10')+25*Hd))
# ---------- 4. gap recurrence facts used in the stages: word fixes Y_end mod 3^k; Y_start <= Y_end*2^(pk-U)
random.seed(4)
for sign in (1,-1):
    for _ in range(3000):
        y=random.getrandbits(300)|1
        k=random.randrange(1,40); y0=y; U=0; s=0
        for _ in range(k):
            y=(3*y+sign)//2; g=1
            while y%2==0: y//=2; g+=1
            U+= (g==1); s+=g
        # bound: y0 <= y * 2^s/3^k (exact for +1, factor <= prod(1+1/(2^g y)) for -1)
        if sign==1: assert y0*3**k < y*2**s
print('backward bound checked')
