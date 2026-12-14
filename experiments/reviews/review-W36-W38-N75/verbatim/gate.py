"""Integer upper envelopes for arbitrarily late successes."""
from functools import cache


@cache
def powers(n):
    return [3**i for i in range(n+1)]


def walk(n,h,num,den):
    # At time j with a odd decisions, compare num * 3**a with den * 2**j.
    p=powers(n)
    active=[1]
    early=0
    lo=0
    for j in range(1,n+1):
        den*=2
        if not active:break
        row=[active[0]]+[a+b for a,b in zip(active,active[1:])]+[active[-1]]
        while row and p[lo]*num<=den:
            row.pop(0)
            lo+=1
        while row and p[lo+len(row)-1]*num>den<<h:
            early+=row.pop()<<(n-j)
        active=row
    return early,sum(active)


def gates(k,h,p=7):
    assert k>p>=2 and h>=2
    n=k-p
    B=1<<k
    f=l=0
    for j in range(1,((1<<p)+2)//3+1):
        U=B+j*(3<<n)
        a,b=walk(n,h,3*U,3*B-n)
        f+=2*a
        l+=2*b
    return f,l


def cap(k):
    # Also covers any k-step word that stays strictly above its own input u>B.
    B=1<<k
    return walk(k,k+1,3*B,3*B-k)[1]


def last_h(k,count):
    return k-(count-1).bit_length()


if __name__=='__main__':
    for k in (12,16,20,24,29,32,42,64,100,128,256,512):
        lim=last_h(k,cap(k))
        out=[]
        for h in range(2,lim+4):
            a,b=gates(k,h)
            if (a+b)<<h>1<<k:break
            out.append(h)
        print(k,lim,out[-1] if out else 0,flush=True)
