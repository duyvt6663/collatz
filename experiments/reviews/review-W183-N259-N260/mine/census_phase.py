# Census of real integer shortcut paths in the rho=(9/8)^(1/3) band (control for W183 section 3, phase recovery).
# 3n+1: paths with A rho^j <= y_j+5 <= 3 A rho^j for 0<=j<=J for SOME A>0 (float screen, exact re-check with cubes).
# 3n-1 mirror: paths with A rho^j <= y_j and y_j-15 <= 3 A rho^j (the mirror needs an upper allowance, see report).
# Prediction (asymptotic theorem, finite window): parity word is a concatenation of 011/101 after dropping <=2 leading
# and <=2 trailing decisions.
from fractions import Fraction as F
from math import log
import sys
J=int(sys.argv[1]); LO,HI=1<<int(sys.argv[2]),1<<int(sys.argv[3])
r=F(9,8); lr=log(9/8)/3; l3=log(3)
def census(sign,lowshift,upshift):
    res=dict(starts=HI-LO,feasible=0,triple_ok=0,bad=[]); words={}
    for y0 in range(LO,HI):
        y=y0; lomin=log(y+lowshift); himax=log(y+upshift)-l3; ok=True; yy=[y]
        for t in range(1,J+1):
            y=(3*y+sign)//2 if y&1 else y//2; yy.append(y)
            a=log(y+lowshift)-t*lr; b=log(y+upshift)-t*lr-l3
            if a<lomin: lomin=a
            if b>himax: himax=b
            if himax>lomin+1e-9: ok=False; break
        if not ok: continue
        amax=min(F(yy[t]+lowshift)**3/r**t for t in range(J+1))
        amin=max(F(yy[t]+upshift)**3/(27*r**t) for t in range(J+1))
        if amin>amax: continue
        res['feasible']+=1
        w=''.join(str(yy[t]&1) for t in range(J))
        good=False
        for a0 in range(3):
            for e in range(J-2,J+1):
                body=w[a0:e]
                if len(body)%3: continue
                if all(body[3*i:3*i+3] in ('011','101') for i in range(len(body)//3)): good=True
        res['triple_ok']+=good
        if not good and len(res['bad'])<5: res['bad'].append((y0,w))
        if res['feasible']<=2: res.setdefault('examples',[]).append((y0,w))
        words[w]=words.get(w,0)+1
    res['distinct_words']=len(words)
    return res
print('J=%d, starts in [2^%s,2^%s)'%(J,sys.argv[2],sys.argv[3]))
print('3n+1, band on y+5:',census(1,5,5))
print('3n-1, lower edge on y, upper on y-15:',census(-1,0,-15))
print('3n+1, no shift (band on y itself):',census(1,0,0))
