
# Independent check of W122 (review-W122-W123-N148). Light compute.
import sys, itertools, random
from fractions import Fraction as F

SIGN = 1  # +1: 3n+1 ; -1: 3n-1 mirror
def step(x, sg):
    return (3*x+sg)//2 if x%2 else x//2
def preds(y, sg):
    out=[(2*y,0)]
    # odd predecessor u with (3u+sg)/2 = y  => u=(2y-sg)/3, must be odd positive
    if (2*y-sg)%3==0:
        u=(2*y-sg)//3
        if u>0 and u%2==1: out.append((u,1))
    return out

def word(blocks):
    bits=[]
    for L,p in blocks:
        for g in [1]*L+[2]+[1]*p+[3]:
            bits += [1]+[0]*(g-1)
    return bits

def seed(blocks, J, sg, lift=0):
    # 2-adic lifting bit by bit (independent of the author's closed form):
    bits=word(blocks)+[1]
    n=len(bits)-1
    w=1  # bits[0]==1
    for i in range(1,n+1):
        x=w
        for k in range(i): x=step(x,sg)
        if x%2!=bits[i]: w+=2**i
    # CRT with 3^J | w
    M=2**(n+1)
    t=(-w*pow(M,-1,3**J))%(3**J) if J>0 else 0
    w=w+M*t + lift*M*3**J
    assert w%(3**J)==0 and w>0
    xs=[w]
    for _ in range(n): xs.append(step(xs[-1],sg))
    assert [x%2 for x in xs]==bits
    return xs

def J_of(K):
    j=0
    while 3**j<2**K: j+=1
    return j

def prefix_test(xs, K, sg, maxdepth=46):
    """For every prefix r (1..n) build the full inverse tree of x_r to depth r+K
    and report rivals (start,time) with multiplier >= actual prefix multiplier."""
    n=len(xs)-1
    bad=[]
    for r in range(1,n+1):
        A=sum(x%2 for x in xs[:r])
        D=r+K
        if D>maxdepth: return bad,'depth-cap'
        level={xs[r]:0}
        for d in range(1,D+1):
            nxt={}
            for y,m in level.items():
                for u,o in preds(y,sg):
                    nxt[u]=m+o
            level=nxt
            for u,m in level.items():
                if 3**m*2**r>=3**A*2**d and not (d==r and u==xs[0]):
                    bad.append((r,d,u,m,A))
        if bad: return bad,'ok'
    return bad,'ok'


def marks_explicit(blocks, xs, sg):
    """Forward witness check for the p marked dates of each block (sign-aware)."""
    n=len(xs)-1; pos=0; cnt=0; first3=0
    for L,p in blocks:
        # odd inputs after gap 2 start at pos+L+2 ; the last p of the p+1 are at pos+L+3 ... pos+L+p+2
        for k in range(p):
            i=pos+L+3+k
            x=xs[i]
            v=(x-2*sg)//3
            assert 3*v+2*sg==x and v>0
            if k==0 and v%3==0: first3+=1
            r=(pos+L+p+5)-i      # merge at the block end
            ys=[v]
            for _ in range(r): ys.append(step(ys[-1],sg))
            assert ys[-1]==xs[i+r] and r<=52
            assert sum(y%2 for y in ys[:-1])==sum(y%2 for y in xs[i:i+r])+1
            cnt+=1
        pos+=L+p+5
    return cnt, first3

out=[]
sg=int(sys.argv[1]) if len(sys.argv)>1 else 1
random.seed(1)
# 1. positive tests: hypotheses L>=4, p>=1, 3^J | w
cases=[]
for L in (4,5,6):
    for p in (1,2,3,4,5):
        cases.append([(L,p)])
for a,b in itertools.product([(4,1),(4,2),(5,1),(4,3),(6,2)],repeat=2):
    cases.append([a,b])
cases += [[(4,1),(4,1),(4,1)],[(4,2),(5,1),(4,1)],[(4,1),(4,3),(4,2)]]
tot=0;viol=0;skipped=0
for bl in cases:
    N=sum(L+p+5 for L,p in bl)
    for K in (0,1,2,3,5,8,12):
        if N+K>44: skipped+=1; continue
        for lift in (0,1,7):
            xs=seed(bl,J_of(K),sg,lift)
            bad,st=prefix_test(xs,K,sg)
            tot+=1
            if bad: viol+=1; out.append(('VIOL',bl,K,lift,bad[:2]))
print('sign',sg,'hypotheses met: tests',tot,'violations',viol,'skipped(depth>44)',skipped)
for o in out[:8]: print(o)

# 2. necessity probes
def probe(name, bl, K, J):
    xs=seed(bl,J,sg,0)
    bad,st=prefix_test(xs,K,sg)
    print(name, bl, 'K',K,'J',J, 'violations' if bad else 'no violation', bad[:1])
probe('no 3^J (J=0)',[(4,1),(4,1)],4,0)
probe('no 3^J (J=0)',[(4,1),(4,1)],8,0)
probe('no 3^J (J=0)',[(4,2),(4,1)],6,0)
probe('J one short',[(4,1),(4,1)],8,J_of(8)-1)
probe('L=3',[(3,1),(3,1)],0,0)
probe('L=3',[(3,2),(3,2)],0,0)
probe('L=2',[(2,1),(2,1)],0,0)
probe('p=0',[(4,0),(4,0)],0,0)
probe('p=0',[(5,0),(5,0),(5,0)],0,0)

# 3. marks on long blocks (sign-aware explicit witnesses)
for bl in ([(4,50)]*10, [(4,1)]*30, [(7,13),(4,50),(9,2)]):
    xs=seed(bl,J_of(20),sg,3)
    N=len(xs)-1
    c,f3=marks_explicit(bl,xs,sg)
    pm=all(3**sum(x%2 for x in xs[:j])>2**j for j in range(1,N+1))
    print('blocks',len(bl),'N',N,'marks',c,'first-competitor-div-by-3',f3,'of',len(bl),'all prefix mult>1',pm)
