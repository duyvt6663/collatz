# Referee spot checks of finite numbers in W168, W170, W172, W173, W174 (light compute).
from fractions import Fraction as F
from itertools import product
def T(y, s=1): return (3*y+s)//2 if y & 1 else y//2
def walk(x, n, s=1):
    p=[x]
    for _ in range(n): p.append(T(p[-1], s))
    return p

# ---- W168: start 11,071, level 24,911, three 8-step trips with 5 odd inputs, peaks > 4.505 L
p = walk(11071, 40); L = 24911
assert p[2] == L
rows=[]
for a,b in ((2,10),(10,18),(18,26)):
    seg=p[a:b+1]; word=''.join(str(v&1) for v in seg[:-1])
    c = 256*seg[-1]-243*seg[0]
    assert all(v > L for v in seg[1:-1]) and seg[-1] <= L and seg[0] <= L
    rows.append((a,b,word,max(seg),seg[-1],c, max(seg) > F(4505,1000)*L))
print('W168 trips', rows)
d = next(j for j in range(1,len(p)) if p[j] < 11071)
print('W168 first descent below 11071 at step', d, 'value', p[d])
# census of launches u <= L making qualifying trips (8 steps, 5 odd, first return, peak > 4.505L)
def trip(u):
    seg=[u]
    for _ in range(8): seg.append(T(seg[-1]))
    ok = (sum(v&1 for v in seg[:-1])==5 and all(v> L for v in seg[1:-1]) and seg[-1] <= L
          and max(seg)*1000 > 4505*L)
    return seg[-1] if ok else None
cnt=[0]*6
for u in range(1, L+1):
    k=0; v=u
    while True:
        w=trip(v)
        if w is None: break
        k+=1; v=w
        if k==5: break
    for t in range(1,k+1): cnt[t]+=1
print('W168 census: launches with >=1,>=2,>=3,>=4 back-to-back trips:', cnt[1:5])

# ---- W170 section 1: every 7-decision word has max/min pure multiplier ratio >= 81/32 over 8 dates
worst=None
for w in product((0,1), repeat=7):
    m=[F(1)]
    for b in w: m.append(m[-1]*(F(3,2) if b else F(1,2)))
    r=max(m)/min(m)
    if worst is None or r<worst: worst=r
print('W170 min over 128 words of max/min =', worst, ' >= 81/32:', worst >= F(81,32),
      ' actual ratio lower bound (81/32)/(601/600)^7 =', float(F(81,32)/F(601,600)**7))

# ---- W172: start 4,395
p = walk(4395, 40)
print('W172 states 3,5,13,22,24,32:', [p[i] for i in (3,5,13,22,24,32)], ' min over 1..32:', min(p[1:33]), 'at', p.index(min(p[1:33])))
print('W172 first descent date', next(j for j in range(1,40) if p[j] < 4395))
def rnd(q): return (2*q.numerator + q.denominator)//(2*q.denominator)   # nearest integer (ties up)
for s in (3,22):
    u=p[s]; v=rnd(F(3*u+1,4)); w=rnd(F(162*v+349,128)); z=rnd(F(3*w+1,4))
    print('  piece', s, (u,v,w,z), 'actual', (p[s],p[s+2],p[s+8],p[s+10]), 'gap corr*64 =', 64*p[s+8]-81*p[s+2])

# ---- W173 constants
rho44 = F(3**27, 2**44) + F(8,200); rho32 = F(3**20,2**32) + F(8,200)
print('W173 rho44 =', float(rho44), ' 44/(1-rho) =', float(44/(1-rho44)), ' rho32 =', float(rho32), ' 32/(1-rho) =', float(32/(1-rho32)))

# ---- W174 section 2 one-step identity (note #1197), both signs, on real paths:
# windows i->j and i+1->j+1 with y_i, y_j odd have equal odd count and e' = (3E + s*1 - s_mult)/2 (s = +1),
# e' = (3E - 1 + s_mult)/2 for 3x-1.
def chk(sg, x0, n=400):
    p=walk(x0, n, sg); tested=0
    for i in range(0, 200):
        for j in range(i+1, i+120):
            if p[i]&1 and p[j]&1:
                a=sum(v&1 for v in p[i:j]); s=F(3**a, 2**(j-i)); E=p[j]-s*p[i]
                a2=sum(v&1 for v in p[i+1:j+1]); E2=p[j+1]-s*p[i+1]
                assert a2==a
                assert E2 == (3*E + sg - sg*s)/2
                tested+=1
    return tested
print('W174 one-step identity checks: 3x+1', chk(1, 2788008987), ' 3x-1', chk(-1, 10**12+39))
