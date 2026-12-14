from fractions import Fraction
from random import Random

def seed(e):
    # Solve the affine congruence once for the entire prefix.
    x=0
    for j,b in enumerate(e):x=9*x+(b<<(3*j))
    M=1<<(3*len(e))
    return x*pow(9,-len(e),M)%M

def first(e,d):
    # Test by reducing the actual finite representative at each step.
    M=8**d
    v=seed(e)
    for j in range(len(e)-d):
        r=v%M
        v=(9*v-e[j])//8
        c=(8*(v%M)-9*r+e[j])//M
        if c:return j,c

def run(e,d,k):
    times=[]
    for h in range(d,d+k):
        f=first(e,h)
        if f is None or f[1]!=-8:break
        times.append(f[0]+1)
    return times

def frequency(k):
    s=1
    while 9**s<8**(s+k-1):s+=1
    return Fraction(1,8**(s+k-1))-Fraction(63,64*9**s)

def check(e,d,k):
    assert not any(i*j for i,j in zip(e,e[1:]))
    v=seed(e)
    assert 2<=v<8**d
    times=[]
    for j,b in enumerate(e,1):
        assert v%8==b
        v=9*v//8
        if len(times)<k and v>=8**(d+len(times)):times.append(j)
    assert len(times)==k and run(e,d,k)==times
    assert all(y-x in [17,18] for x,y in zip(times,times[1:]))
    return times

def pattern(mask,groups):
    return [b for i in range(groups) for b in (1,0,(mask>>i)&1,0)]

def search(depth,b,k,cutoff,phase,trial):
    # Match low bits of rounded modular weights in a binary tree.
    lists=1<<depth
    groups=lists*b
    n=4*groups
    d=n-cutoff
    width=(depth+1)*b
    mod=1<<width
    M=1<<(3*n)
    h=M//mod
    def weight(r):return ((r+h//2)//h)%mod
    w=pow(9,-1,M)
    fixed=0
    a=[]
    for i in range(n):
        if i%4==0:fixed+=w
        if i%4==2:a.append(weight(w))
        w=8*(w+((-w%9)*pow(M,-1,9)%9)*M)//9%M
    target=int(phase*(1<<(width-3*cutoff)))
    shift=(weight(fixed)-target)%mod
    rng=Random(trial)
    ids=list(range(groups))
    rng.shuffle(ids)
    def tree(i,level):
        if level==0:
            L=[(shift if i==0 else 0,0)]
            for j in ids[i*b:i*b+b]:
                # Store decisions in tree order, so the masks stay small.
                bit=len(L)
                L+=[((x+a[j])%mod,y|bit) for x,y in L]
            return L
        left=tree(i,level-1)
        right=tree(i+(1<<(level-1)),level-1)
        size=(1<<b) if level<depth else (1<<(2*b))
        carry=mod>>(b*level)
        step=b*(1<<(level-1))
        match={}
        for x,y in left:match.setdefault(x%size,[]).append((x,y))
        out=[]
        for x,y in right:
            for z,t in match.get((-x)%size,()):
                out.append((((z+x)>>b)%carry,t|(y<<step)))
        return out
    for _,m in tree(0,depth):
        mask=sum(((m>>i)&1)<<j for i,j in enumerate(ids))
        e=pattern(mask,groups)
        if len(run(e,d,k))==k:
            return mask,check(e,d,k)
    return None

if __name__=='__main__':
    for trial in range(10):
        hit=search(4,14,2,19,Fraction(63,64),trial)
        print(trial,hit,flush=True)
        if hit:break
