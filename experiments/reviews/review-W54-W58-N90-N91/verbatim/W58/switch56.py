"""Finite state certificate and independent reverse search. Python 3.10+."""
from functools import cache

guard='AAABBBBBBABB'
root=frozenset({(1,9)})
digits={'A':'110','B':'101'}

@cache
def children(state,letter):
    # Undo the paired recurrence, moving left to right in the reference word.
    d,c=state
    a=5 if letter=='A' else 7
    out=set()
    for s in range(d+2):
        D=d+1-s
        for f in range(s+1):
            b=3+(2<<f)
            C,r=divmod(9*c+b-(a<<d),1<<(s+2))
            if not r and 0<=C<(7<<D) and C%2==int(D>0):
                out.add((D,C))
    return frozenset(out)

def active(word,S=frozenset(),trace=False):
    for t in word:
        S=frozenset(v for u in S|{(0,4)} for v in children(u,t))
        if trace:print(t,sorted(S))
        if (0,0) in S:break
    return S

def endpoint(word):
    bits=''.join(digits[t] for t in word)
    B=0
    for j,t in enumerate(bits):
        if t=='1':B=3*B+(1<<j)
    M=1<<len(bits)
    x=(-B*pow(9**len(word),-1,M))%M
    v=x
    p=1
    for j,t in enumerate(bits,1):
        assert v%2==int(t)
        if v%2:v=3*v+1;p*=3
        v//=2
        assert p>1<<j
    return x,v

def shortcut(X,k):
    # Directly try every inverse path which can still beat (9/8)^k.
    # If b=2k has been reached a shorter path would already win.
    stack=[(X,0,0)]
    powers=[3**i for i in range(2*k+1)]
    while stack:
        v,b,m=stack.pop()
        if powers[b]<<(3*k)>powers[-1]<<m:return v,b,m
        if m-b>=k:continue
        if v%3==2:stack.append(((2*v-1)//3,b+1,m+1))
        if v%3:stack.append((2*v,b,m+1))
    return None

if __name__=='__main__':
    active(guard+'ABABB',trace=True)
    w='AAAA'+'B'*9+'AABB'
    print('Control',shortcut(endpoint(w)[1],len(w)))
