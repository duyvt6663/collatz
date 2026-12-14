"""Count positive starts <= 2**76 completing consecutive W108 triples."""
from collections import Counter
from hashlib import sha256

def lengths(x):
    # Completion requires the state after each triple to be odd.
    n=0
    while True:
        d=x%16
        if d not in (7,11):
            break
        x=(27*x+(19 if d==7 else 23))//16
        if x%2==0:
            break
        n+=1
    return n

def affine(depth=19):
    # At each lift the existing image changes by 27**j per lift digit.
    level=[(0,0)]
    step=scale=1
    for _ in range(depth):
        inv=pow(scale,-1,16)
        nxt=[]
        for x,y in level:
            for d,c in [(7,19),(11,23)]:
                digit=(d-y)*inv%16
                nxt.append((x+step*digit,(27*(y+scale*digit)+c)//16))
        level=nxt
        step*=16
        scale*=27
    return {x:depth+lengths(y) for x,y in level if y%2}

def parity(depth=19):
    # Enumerate affine numerators from scratch by parity rules, then invert.
    numerators=[0]
    for i in range(depth):
        nxt=[]
        for w in [(1,1,1,0),(1,1,0,1)]:
            delta=0
            for j,b in enumerate(w):
                delta=3**b*delta+b*(1<<(4*i+j))
            nxt.extend(27*c+delta for c in numerators)
        numerators=nxt
    mod=16**depth
    inv=pow(27**depth,-1,mod)
    out={}
    for c in numerators:
        x=(-c*inv)%mod or mod
        y=x
        n=0
        while y%2:
            word=0
            for _ in range(4):
                word=word*2+y%2
                y=(3*y+1)//2 if y%2 else y//2
            if word not in (14,13) or y%2==0:
                break
            n+=1
        if n>=depth:
            out[x]=n
    return out

def stats(out):
    print(sorted(Counter(out.values()).items()))
    peak=max(out.values())
    print("maximum and smallest witness",peak,
          min(x for x,n in out.items() if n==peak))
    print(sha256(str(sorted(out.items())).encode()).hexdigest())

if __name__=="__main__":
    ref=affine()
    stats(ref)
    assert ref==parity()
    print("both methods agree")
