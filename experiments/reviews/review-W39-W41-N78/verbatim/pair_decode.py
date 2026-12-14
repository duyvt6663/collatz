"""Backward decoding for W36 first crossings. No time cutoff."""
from math import comb
from join import step


def encode(x,u):
    gaps=[]
    visited=set()
    while x!=u:
        if x in visited:
            raise ValueError("endpoint absent")
        visited.add(x)
        if x%2:
            gaps.append(0)
        else:
            gaps[-1]+=1
        x=step(x)
    return [e//2 for e in gaps[::-1]]


def decode(y,code):
    for d in code:
        if y%3==0: raise ValueError("no odd predecessor")
        e=(y%3==1)+2*d
        y=((y<<(e+1))-1)//3
    return y


def q_for(j):
    q=0
    while 3**q<1<<j:
        q+=1
    return q


def suffix_count(q,r):
    return (1<<q)*comb(q+r,r)


def recover(k,u,z,r):
    B=1<<k
    if not B<u<=z: return
    v=u
    for _ in range(k):
        v=step(v)
        if v<=z: return
    # A branch closes on an earlier qualifying stretch, a repeat or a base input.
    stack=[(u,0,r,frozenset())]
    while stack:
        v,s,left,seen=stack.pop()
        if v<=B:
            if B//2<v<B: yield v
            continue
        if not v%3 or v in seen: continue
        seen=seen|{v}
        for d in range(left+1):
            w=v
            c=s
            for _ in range((v%3==1)+2*d):
                w*=2
                c=c+1 if w>z else 0
                if c>=k or w in seen: break
            else:
                w=(2*w-1)//3
                c=c+1 if w>z else 0
                if c<k: stack.append((w,c,left-d,seen))


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    for j in [19,22,23,128,256]:
        q=q_for(j)
        print("j,q,relative ceilings",j,q,[suffix_count(q,r)/2**j for r in range(3)])
    for x,t in [(502840991,114),(394393759,77),(479707247,72)]:
        u=x
        for _ in range(t):u=step(u)
        code=encode(x,u)
        z=1<<52 if t==72 else u
        assert decode(u,code)==x
        print("endpoint, source, odd count, pairs, first 14",u,x,len(code),sum(code),sum(code[:14]))
        for r in range(min(2,sum(code))+1):
            print("budget",r,sorted(recover(29,u,z,r)))
    print("Top crossing")
    for r in range(1,5):
        print("budget",r,sorted(recover(29,u,z,r)))


def residues(q,r):
    """Distinct ternary residues for q blocks with at most r pairs."""
    levels=[{0} for _ in range(r+1)]
    for i in range(1,q+1):
        m=3**i
        nxt=[]
        for budget in range(r+1):
            out=set()
            for e in range(2*budget+2):
                inv=pow(2,-1-e,m)
                out.update((3*x+1)*inv%m for x in levels[budget-e//2])
            nxt.append(out)
        levels=nxt
    return levels[r]


if __name__=='__main__':
    for q in [12,14,15]:
        print("q, distinct counts",q,[len(residues(q,r)) for r in range(3)])
