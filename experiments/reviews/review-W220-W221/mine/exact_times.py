"""Independent exact first-arrival times by breadth-first inverse search (not W221's DFS).
d_Y(v) = least n such that some start 1<=s<=Y has T^n(s)=v.  Pruning: a state w>Y at depth n can only
lead to a start at depth n+k if w+1 <= (3/2)^k (Y+1); multiples of 3 above Y only have doubling predecessors."""
import sys, time
def T(v): return (3*v+1)//2 if v&1 else v//2
def dY(target,Y,N):
    if target<=Y: return 0
    layer=[target]
    for n in range(1,N+1):
        k=N-n; nxt=[]; lim=(Y+1)*3**k
        for z in layer:
            if z%3==0: continue
            for w in ((2*z,) + (((2*z-1)//3,) if z%3==2 else ())):
                if w<=Y: return n
                if (w+1)*2**k<=lim: nxt.append(w)
        layer=nxt
        if not layer: return None
    return None
def run(Y,x,H,Z,u,LB,UB):
    t=time.time()
    # forward witnesses
    p=[x]
    while p[-1]!=H and len(p)<=UB+1: p.append(T(p[-1]))
    assert p[-1]==H; w=''.join(str(v&1) for v in p)
    q=[u]
    for _ in range(35): q.append(T(q[-1]))
    assert q[-1]==Z and T(H)==Z and u<=Y and x<=Y and min(p[1:])>Y
    dz=dY(Z,Y,35); dh=dY(H,Y,len(p)-1)
    print(f'Y=2^{Y.bit_length()-1} path x->H length {len(p)-1}, parities x..H contain 00: {"00" in w}, H odd: {H&1}; '
          f'd_Y(Z)={dz} d_Y(H)={dh} claimed lower bound {LB} ({time.time()-t:.1f}s)')
    return dh
if __name__=='__main__':
    rows=[(2**62,4048700150592091439,7897364729740100587,11846047094610150881,4323489858078566399,42,45),
          (2**71,2183824311508369804991,4043436124054259293537,6065154186081388940306,2213618804802550425599,47,53),
          (2**80,883447800368352557212415,2070231102175467659723563,3105346653263201489585345,1133368342534308724402175,50,59)]
    for r in rows[:int(sys.argv[1]) if len(sys.argv)>1 else 3]: run(*r)
