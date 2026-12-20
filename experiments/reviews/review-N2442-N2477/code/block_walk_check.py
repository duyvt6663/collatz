"""Deterministic content of N2442 section 2, tested on parity sequences chosen to stress it.
h_i = i - q_i*alpha (alpha = log2 3), R = b - h at a record.  While R > 400u: the test (3) on the next n = floor(R)
inputs requires |q_{i+l} - q_i - l/2| <= sqrt(u R) for 1 <= l <= n; the next record is the date of the largest h in
[i, i+n].  Claims checked on every block of every sequence that passes its tests:
  (i)   increase of h  >  0.12 R  and  <= n  (so the new R is in [0, 0.88 R));
  (ii)  total inspected length < 9 b;
  (iii) for every date j up to the final record:  h_j <= b  and  |h_j - d j| <= (alpha/(1-sqrt(.88))) sqrt(b u) < 26 sqrt(b u);
  (iv)  final record has h >= b - 400u.
Strategies: 'hi' keeps the odd count at the top of the allowed band (slowest growth of h), 'lo' at the bottom,
'zig' alternates block by block, 'rand' fair coins conditioned (by rejection per step) to stay in the band."""
import math, random, sys
alpha=math.log2(3); d=1-alpha/2
def run(b,u,strategy,rng):
    i=0; q=0; h=0.0
    hs_dev=0.0; total=0; blocks=0; maxh=0.0
    cap=alpha/(1-math.sqrt(.88))*math.sqrt(b*u)
    while True:
        R=b-h
        if not (R>400*u): break
        n=math.floor(R); band=math.sqrt(u*R)
        best_h=h; best_l=0; ql=0
        mode=strategy if strategy!='zig' else ('hi' if blocks%2==0 else 'lo')
        path=[]
        for l in range(1,n+1):
            # allowed values of ql after this step: |ql - l/2| <= band
            can_odd = abs(ql+1-l/2)<=band
            can_even= abs(ql-l/2)<=band
            assert can_odd or can_even
            if mode=='hi': step = 1 if can_odd else 0
            elif mode=='lo': step = 0 if can_even else 1
            else:
                step = rng.randint(0,1)
                if step==1 and not can_odd: step=0
                if step==0 and not can_even: step=1
            ql+=step
            hl=h+l-ql*alpha
            path.append(hl)
            dev=abs(hl-d*(i+l))
            # track only up to the next record; so store and decide after
            if hl>best_h: best_h=hl; best_l=l; best_q=ql
        inc=best_h-h
        assert inc>0.12*R, ('increase',b,u,strategy,R,inc)
        assert inc<=n+1e-9
        for l in range(1,best_l+1):
            hl=path[l-1]
            assert hl<=b+1e-9
            dev=abs(hl-d*(i+l))
            if dev>hs_dev: hs_dev=dev
        total+=n; blocks+=1
        i+=best_l; q+=best_q; h=best_h
        maxh=max(maxh,h)
    assert total<9*b, ('time',total,b)
    assert h>=b-400*u-1e-9
    assert hs_dev<=cap, ('deviation',hs_dev,cap)
    return blocks,total/b,hs_dev/math.sqrt(b*u),i/b
rng=random.Random(20261220)
print(' b        u     strategy blocks  inspected/b  max|h-dj|/sqrt(bu)  final date/b')
worst=0
for b,u in [(4000,1),(40000,1),(400000,1),(400000,10),(400000,100),(400000,999),(2000000,5000),(1000000,2499),(3000000,3)]:
    for st in ('hi','lo','zig','rand'):
        bl,tt,dv,fd=run(b,u,st,rng)
        worst=max(worst,dv)
        print(f'{b:8d} {u:6g} {st:>8s} {bl:6d}  {tt:10.4f}  {dv:18.4f}  {fd:12.4f}')
print('largest observed deviation ratio %.4f  (claimed bound %.4f, stated as 26)'%(worst,alpha/(1-math.sqrt(.88))))
print('all assertions passed')
