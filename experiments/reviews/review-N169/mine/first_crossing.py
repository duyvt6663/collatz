# Ternary (reference) law: expected number of admitted FIRST-CROSSING inverse words reaching running multiplier >= D
# E_fc(D) = sum over first-crossing words of 3^-a. N169 claims E_fc(D) <= D^-2 via the 3/4 auxiliary coin.
# Exact DP over (length s, odd count a), pruning states whose potential w*(P/D)^2 is negligible; the pruned
# potential is an upper bound on the crossing mass lost, so E_fc is bracketed rigorously (up to float error).
import math
def efc(logD):   # logD = ln D
    live={0:1.0}; s=0; got=0.0; pruned=0.0
    l3,l2=math.log(3),math.log(2)
    while live:
        s+=1; nxt={}
        for a,w in live.items():
            for a2,w2 in ((a+1,w/3.0),(a,w)):
                lp = a2*l3 - s*l2
                if lp >= logD: got += w2
                else:
                    pot = w2*math.exp(2*(lp-logD))
                    if pot < 1e-22: pruned += pot
                    else: nxt[a2]=nxt.get(a2,0.0)+w2
        live=nxt
        if s>20000: break
    return got, pruned
for k in (1,2,3,4,6,8,12,16):
    logD = k*math.log(3)/2
    got,pr = efc(logD)
    print("D=3^(%d/2)=%.3f  E_fc=%.6e  D^-2=%.6e  E_fc*D^2=%.5f  pruned<=%.1e" % (k, math.exp(logD), got, math.exp(-2*logD), got*math.exp(2*logD), pr))
