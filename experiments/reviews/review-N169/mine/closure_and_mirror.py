# (A) The forward-closure lemma |F ∩ [1,Y]| <= L|E| + |T^L([1,Y])| tested exactly for MANY L (the lemma holds for every L>=0),
#     with E = the long-G seed set and with random seed sets, for 3n+1 and for the 3n-1 mirror (the lemma is sign-blind).
# (B) Sign test: where 3n-1 breaks the step "every qualifying word starts at an integer <= X".
import random, math
L23 = math.log2(3)
def T(x, sgn):  return (3*x+sgn)//2 if x&1 else x//2
def closure(E, sgn, cap):
    F=set()
    for e in E:
        x=e
        while x not in F:
            F.add(x); x=T(x,sgn)
            if x>cap: raise SystemExit("cap")
    return F
def image_sizes(Y, sgn, Lmax):
    S=set(range(1,Y+1)); out=[len(S)]
    for L in range(1,Lmax+1):
        S={T(x,sgn) for x in S}; out.append(len(S))
    return out
random.seed(1)
for sgn in (+1,-1):
    n=16; Y=1<<n
    img=image_sizes(Y,sgn,400)
    # E_G: seeds <= Y whose first n letters keep every prefix multiplier > 1
    EG=[]
    for x0 in range(1,Y+1):
        x=x0;a=0;ok=True
        for j in range(1,n+1):
            a+= x&1; x=T(x,sgn)
            if not a*L23>j: ok=False;break
        if ok: EG.append(x0)
    sets={"E_G":EG, "random 50":random.sample(range(1,Y+1),50), "random 2000":random.sample(range(1,Y+1),2000)}
    for name,E in sets.items():
        F=closure(E,sgn,1<<62); FY=sum(1 for z in F if z<=Y)
        worst=min(L*len(E)+img[L]-FY for L in range(0,401))
        best=min(range(0,401),key=lambda L:L*len(E)+img[L])
        print("sign %+d  %-11s |E|=%5d |F∩[1,Y]|=%6d  min_L (L|E|+|T^L[1,Y]|) = %d at L=%d ; min slack over L<=400: %d (must be >=0)"
              % (sgn,name,len(E),FY,best*len(E)+img[best],best,worst))
    print("   |T^L([1,2^16])| for L=0,50,100,200,400:", [img[L] for L in (0,50,100,200,400)])
# (B) 3n-1: R(X) infinite on cycles, and seeds above their target off cycles
sgn=-1
cyc=set([1,5,7,10,17,25,37,55,82,41,61,91,136,68,34])
# around 5->7->10->5 the word 110 has P = 9/8 > 1, so R(5) contains (110)^k for every k
print("3n-1: cycle 5->7->10->5 multiplier", 9/8, "> 1, so R(5) is infinite (P=(9/8)^k)")
ex=[]; cnt=0
for x0 in range(1,1<<14):
    x=x0;a=0;s=0
    seen=0
    while s<400:
        a+=x&1; x=T(x,sgn); s+=1
        if a*L23>=s and x<x0 and x not in cyc:
            cnt+=1
            if len(ex)<5: ex.append((x0,x,s,a))
        if x in cyc: seen+=1
        if seen>60: break
print("3n-1, seeds < 2^14: %d (seed,target) pairs with P>=1, target off the cycles and seed > target; first: %s" % (cnt, ex))
