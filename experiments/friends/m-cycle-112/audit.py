"""Independent small-range, source-table and sign controls."""
from certificate import load,prepare,capacity
from collections import Counter

def brute(z):
    best=[0]*5
    for N in range(1,23):
        for n in range((1<<(N-1))|1,1<<N,2):
            total=0
            for r in range(1,5):
                while n%2:
                    total+=1
                    n=(3*n+1)//2
                if total>best[r]:
                    best[r]=total
                while n%2==0:
                    n//=2
        for r in range(2,5): assert z[r,N]==best[r]
    print('Brute force through N=22, final maxima',best[2:])

def mirror():
    for first,expected in [(1,(1,1,0)),(5,(3,2,1)),(17,(11,7,2))]:
        orbit=[]
        n=first
        while n not in orbit:
            orbit.append(n)
            n=(3*n-1)//2 if n%2 else n//2
        P=len(orbit)
        K=sum(x%2 for x in orbit)
        m=sum(x%2 and not orbit[i-1]%2 for i,x in enumerate(orbit))
        assert n==first and (P,K,m)==expected and 2**P<3**K
        print('3n-1',orbit,(P,K,m))

def compare(z,source):
    count=Counter()
    for l in open(source):
        if l.startswith('#'): continue
        r,n,b=map(int,l.split())
        assert z[r,n]==b,(source,r,n,b,z[r,n])
        count[r]+=1
    print(source,dict(count))

if __name__=='__main__':
    assert __debug__
    z=load()
    compare(z,'lean.txt')
    compare(z,'computed.txt')
    brute(z)
    mirror()
    print('Counts',dict(Counter(r for r,n in z)))
