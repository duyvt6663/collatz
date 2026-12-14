# Supplement: N150 prefixes under the stronger multiplier notion of N151
# (rivals of ANY length <= prefix length, compared by 3^a/2^s). Referee script.
from math import log
import sys
exec(open('indep_n150.py').read().split('out=[]')[0])
L3,L2=log(3),log(2)
def beaten(y,i,ai,actual_start):
    tgt=ai*L3-i*L2
    stack=[(y,0,0)]
    while stack:
        z,s,a=stack.pop()
        if s>0:
            v=a*L3-s*L2
            if v>tgt+1e-12 or (abs(v-tgt)<1e-12 and z!=actual_start): return True
        if s==i: continue
        if (a+(i-s))*L3-i*L2<=tgt-1e-12: continue
        stack.append((2*z,s+1,a))
        if z%3==2: stack.append(((2*z-1)//3,s+1,a+1))
    return False
bad=0; tested=0
for k in range(0,7):
    word=U+'1'*k+'00'; N=len(word)
    for c in (4,5,6):
        for m27 in [r for r in range(27) if r%3==c%3]:
            x=seed_for(word,mod27=m27); xs=traj(x,N)
            o=0
            for i in range(1,N):
                o+=xs[i-1]&1
                tested+=1
                if beaten(xs[i],i,o,x): bad+=1; print('beaten',k,c,m27,i); break
print('proper prefixes tested',tested,'beaten under multiplier notion',bad)
