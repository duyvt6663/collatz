# Soundness of N147's obstruction on real integers (referee, 14 Dec 2026).
# Every reversed gap word rejected by the inverse test is realized on large integers;
# brute force over all predecessors must find a date whose actual input is beaten.
import random, itertools
CAP=150
def back(s,b,a):
    d,z=s; h=d+b-a; num=2*z+3**d*b-a
    if h<0 or h>2 or num%3**a: return None
    e=num//3**a
    return (h,e) if 0<=e<=CAP*3**h else None
def cross(S,bits):
    for b in bits: S={t for s in S for a in (0,1) for t in [back(s,b,a)] if t is not None}
    return S
def reject_at(word):            # word = reversed gaps; return index of the rejecting letter or None
    S={(0,0)}
    for k,g in enumerate(word):
        if g==2 and any(d==0 and z%3==1 for d,z in S): return k
        S=cross(S,[1] if g==1 else [0,1])
    return None
def realize(fw, extra_bits=60):
    bits=[]
    for g in fw: bits += [1]+[0]*(g-1)
    bits.append(1)              # end at an odd date
    n=len(bits); r=0; m=1
    for j in range(n):          # Terras lifting: choose r mod 2^(j+1)
        for cand in (r, r+m):
            x=cand
            for i in range(j): x=(3*x+1)//2 if x&1 else x//2
            if x&1==bits[j]: r=cand; break
        m*=2
    y0=r+m*random.getrandbits(extra_bits)
    path=[y0]
    for _ in range(n-1): x=path[-1]; path.append((3*x+1)//2 if x&1 else x//2)
    assert [v&1 for v in path]==bits
    return path
def best_by_depth(X,depth):
    layer={X:0}; best=[0]
    for _ in range(depth):
        nl={}
        for v,h in layer.items():
            nl[2*v]=max(nl.get(2*v,-1),h)
            if v%3==2:
                u=(2*v-1)//3; nl[u]=max(nl.get(u,-1),h+1)
        layer=nl; best.append(max(layer.values()))
    return best
random.seed(7)
rej=[w for n in range(1,19) for w in itertools.product((1,2),repeat=n) if reject_at(w) is not None]
print('rejected reversed words of length <= 18:', len(rej), ' shortest length', min(map(len,rej)))
extra=[]
while len(extra)<150:
    w=tuple(random.choice((1,2)) for _ in range(random.randrange(19,24)))
    if reject_at(w) is not None: extra.append(w)
ok=0; at_pred=0
for w in rej+extra:
    k=reject_at(w); fw=list(reversed(w))
    for trial in range(2):
        path=realize(fw); n=len(path)-1
        best=best_by_depth(path[-1],n)
        odd=[0]*(n+1)
        for i in range(n-1,-1,-1): odd[i]=odd[i+1]+(path[i]&1)
        beaten=[i for i in range(n+1) if best[n-i]>odd[i]]
        assert beaten, w
        # the predicted date: the even input just left of the right boundary of letter k
        right = n - sum(w[:k])       # date index of the right boundary odd input of letter k
        assert path[right-1]%2==0 and best[n-(right-1)]>odd[right-1], (w,k)
        ok+=1
print('realizations tested: %d; every one beaten exactly at the predicted even input' % ok)
