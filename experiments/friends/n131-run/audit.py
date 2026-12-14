"""Cross-check every group and compute conditional bounds using rational arithmetic."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from subprocess import check_output

def compare(cut, name):
    lines = Path(f'cut{cut}.txt').read_text().splitlines()
    author = Path('orig',name+'.stderr').read_text().splitlines()
    assert author[-1].startswith('exit 0 ')
    expected = {}
    for j in range(1,cut+1):
        for extra in [0,1]:
            k = cut+extra-j
            if extra<=k<=min(j,27):
                expected[j,k] = (comb(j-extra,k-extra),
                                 sum(comb(65-j,i) for i in range(28-k)))
    published = {}
    for line in author[:-1]:
        j,k,l,r,c = map(int,line.split())
        published[j,k] = (l,r,c)
    assert len(published)==len(author)-1==len(expected)==len(lines)-1
    extra_rows = Path(f'cross{cut}.stderr').read_text().splitlines()
    assert extra_rows[-1].startswith('exit 0 ') and len(extra_rows)==len(lines)
    extra_cost = {}
    for row in extra_rows[:-1]:
        j,k,l,r,c = map(int,row.split())
        extra_cost[j,k] = (l,r,c)
    words = lo = hi = hits = 0
    for line in lines[:-1]:
        j,k,l,r,c1,c2,h = map(int,line.split())
        assert expected.pop((j,k))==(l,r)
        assert published.pop((j,k))==(l,r,c1 if cut==47 else c2)
        assert extra_cost.pop((j,k))==(l,r,c2 if cut==47 else c1)
        words+=l*r
        lo+=c1
        hi+=c2
        hits+=h
    assert not expected and not published
    assert [words,lo,hi,hits]==list(map(int,lines[-1].split()[1:]))
    assert words==sum(comb(65,i) for i in range(28))
    assert [words,lo if cut==47 else hi]==list(map(int,Path('orig',name+'.txt').read_text().split()))
    assert [words,hi if cut==47 else lo]==list(map(int,Path(f'cross{cut}.txt').read_text().split()))
    print('cut',cut,'groups',len(lines)-1,'words',words,'prices',lo,hi,'hits',hits)
    return lo,hi

def terms():
    p=3**65
    tab=[(p//2<<64)//p]
    for i in range(65):
        for k in range(i+2):
            residue=3**i * pow(2,k-2*i-3,p)%p
            tab.append((residue<<64)//p)
    for cut in [46,47]:
        out=check_output([f'scratch/cut{cut}','terms'],text=True)
        assert tab==list(map(int,out.split()))
    print('exact terms per cut including constant',len(tab))

# Expand -log(1-z) where z is 1/2 or 2/3. Geometric remainder.
def log_bounds(a):
    z=F(a-1,a)
    partial=sum(z**j/j for j in range(1,321))
    return partial,partial+z**321/(321*(1-z))

def show(x):
    # Truncate down. All decisions below use the fractions.
    v=x*10**10//1
    return f'{v//10**10}.{v%10**10:010}'

def verify():
    B=2075*2**60
    N,A=217976794617,137528045312
    P,K,Q=3**65,2**38,2**20
    L=6449588823
    l2,h2=log_bounds(2)
    l3,h3=log_bounds(3)
    lower,upper=3*B*(N*l2-A*h3),3*B*(N*h2-A*l3)
    assert L<lower<upper<L+1 and show(lower)==show(upper)
    print('3B delta',show(lower))
    assert 128*B<2*P
    assert 31+F(66,2**26)<F(K*(B-1),2*P)<F(K*B,2*P)<32
    assert F(128*K*B,2*P)<4086
    print('L(B), upper at 128B',show(F(K*(B-1),2*P)),show(F(128*K*B,2*P)))
    # Enumerate rotations by the position whose phase reaches 1.
    phases=[F(3**i,1<<((3**i).bit_length()-1)) for i in range(65)]
    sums=[sum(f/v if v>=f else f/(2*v) for v in phases) for f in phases]
    G=max(sums)/(1-F(65,3*B))
    R=1-F(2**102,P)
    D=1-F(N,3*B)
    h=R*G/(65*27*D)
    t=G+64*h
    a=R/(3*D)
    b=a/3
    space=t+R*G
    assert G<F(95,2) and h>=F(7,512) and space<73
    assert t<F(483,10) and a<F(17,100) and b<F(57,1000)
    print('phase index',sums.index(max(sums)),'G R D h',*map(show,(G,R,D,h)))
    print('t M1 M2 combined spacing',*map(show,(t,a,b,t+a,space)))
    for cut,source in [(47,'run'),(46,'second')]:
        for penalty,cost in zip((F(1,128),F(7,512)),compare(cut,source)):
            C=F(cost,Q)
            marked=R*L-65-(A-65)*penalty-C
            J=R*L-C-h*A-t
            print(' lambda',penalty,'C',show(C),'marked',show(marked),
                  'blocks',max(0,marked//G+1),'J',show(J))
            print(' total dates',J//(t+a)+1,'if M1=0',J//b+1,
                  'spaced',J//space+1,'if t=0',J//a+1)
            if penalty==F(1,128):
                assert marked>900000000 and marked>19000000*G
            else:
                assert J>295000000
                assert 6000000*(t+a)<J and 4000000*space<J
                assert F(483,10)*3000000+F(17,100)*880000000<295000000

if __name__=='__main__':
    terms()
    verify()
