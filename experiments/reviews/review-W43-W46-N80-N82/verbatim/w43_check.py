from itertools import combinations
from math import comb
def prefix(h):
    l=0
    while 15*3**(l-l//4)<=16*2**(l+h):
        l+=1
    return ('1110'*(l+1))[:l]
def start(w,k):
    # Invert each odd/even branch modulo growing powers of two from the right.
    x=0
    for i,b in enumerate(w[::-1],1):
        x=((2*x-1)*pow(3,-1,2**i) if b=='1' else 2*x)%(2**i)
    return x+(15<<(k-4))
def check(k,h):
    front=prefix(h)
    t=len(front)
    n=k-t-4
    p=0
    while 3**p<2**(k+h):p+=1
    if p>n:return
    z=2**(k+h)
    ds=set(); rs=set(); paths=0
    for zeroes in combinations(range(n),n-p):
        end=''.join('0' if i in zeroes else '1' for i in range(n))
        if any(3**end[:j].count('1')<2**j for j in range(1,n+1)):continue
        w=front+end
        x=start(w,k)
        u=[x]
        for i in range(t+k+h):
            v=u[-1]
            if i<len(w):assert v%2==int(w[i])
            u.append((3*v+1)//2 if v%2 else v//2)
        assert min(u[1:])>1<<k and min(u[t:])>z
        d=next(i for i in range(t+1) if min(u[i+1:i+k+1])>z)
        r=next(i for i in range(t+1) if z//2<u[i]<z and u[i]%2 and u[i+1]>z and u[i+1]%2 and min(u[i+1:i+1+k+h])>z//2)
        ds.add(u[d]); rs.add(u[r]); paths+=1
    print(k,h,t,n,p,(comb(n,p)+n-1)//n,paths,len(ds),len(rs))
    assert paths==len(ds)==len(rs) and n*paths>=comb(n,p)
for k,h in [(29,1),(29,2),(36,2),(50,3)]:check(k,h)


def count_tails(n,p):
    row=[1]+[0]*p
    for i in range(1,n+1):
        row=[0]+[(row[a]+row[a-1] if 3**a>2**i else 0) for a in range(1,p+1)]
    return row[p]


assert count_tails(23,19)==5343
assert count_tails(25,24)==23
assert count_tails(35,34)==33
