"""Finite exact tests for the disjoint ternary windows at a common physical edge."""
from itertools import product


def lift(word):
    b,p=13,27
    t,bits=0,0
    for a in word:
        w=2 if a=='A' else 8
        digits=[d for d in range(w) if (b+p*d)%w==int(a=='A')]
        assert len(digits)==1
        d=digits[0]
        t+=d<<bits
        bits+=1 if a=='A' else 3
        if a=='A':
            b,p=(3*(b+p*d)-1)//2,3*p
        else:
            b,p=9*((b+p*d)//8),9*p
    return t,b


def check(word):
    t,end=lift(word)
    x=13+27*t
    rows=[]
    total=active=ones=large=peak=0
    for j,a in enumerate(word):
        if j==0 or word[max(j-2,0):j]=='BA':
            assert x%27==13
            rows.append(1)
        if a=='A':
            assert x%2
            y=(3*x-1)//2
            f=3
        else:
            assert x%8==0
            y=9*x//8
            f=9
        count=0
        for h,g in zip(rows,rows[1:]):
            assert h>=27*g and h%(27*g)==0
        for h in rows:
            total+=1
            P=27*h
            b=x%P
            q=y%(P*f)
            prior=(x//h)%27
            after=(y//(f*h))%27
            assert (27*b)//P==prior and (27*q)//(P*f)==after
            v=abs(f*b-q)
            if 24*v>=f*P:
                assert 1<=prior<=25 or 1<=after<=25
                active+=1
            if prior==13:
                assert 24*v>=f*P
                ones+=1
            if 100*v>=7*f*P:
                count+=1
                large+=1
        rows=[h*f for h in rows]
        peak=max(peak,count)
        x=y
    assert end==x
    return total,active,ones,large,peak


if __name__=='__main__':
    assert __debug__
    samples=[check(''.join(t)) for t in product('AB',repeat=10)]
    for r in ('BA','ABABABBAA','BBA','AAABABB','A','B'):
        samples.append(check(r*(240//len(r))))
    totals=[sum(z) for z in zip(*samples)]
    print("Common-edge checks",totals[0],"jumps ≥1/24",totals[1],"windows 111",totals[2])
    print("Jumps ≥7/100",totals[3],"peak at one date",max(s[4] for s in samples))
