"""W229. Exact paired inverse search. Python 3.10+, assertions on."""
from fractions import Fraction as F
from dataclasses import dataclass


@dataclass(frozen=True,order=True)
class Form:
    slope: F
    intercept: F

    def scaled(self,m,c=0):
        return Form(self.slope*m,self.intercept*m+c)

    def peak(self,gap):
        return self if gap==1 else self.scaled(F(3,2),F(1,2))

    def rules_out(self,low,cap,allowance=0):
        # This form exceeds cap*(low-1)+allowance throughout H>=100.
        a=self.slope-cap*low.slope
        b=self.intercept-cap*(low.intercept-1)-allowance
        return a>=0 and 100*a+b>0


@dataclass(frozen=True)
class Row:
    old: Form
    d: int
    offset: int
    low: Form
    high: Form
    rival: Form


def advance(row,first,ratio,extra):
    for k in ([1] if first else [1,2]):
        v=row.old.scaled(F(2**k,3),F(-1,3))
        # For a live row the new original odd state must exceed Y.
        assert v.intercept<=0
        if v.slope*ratio<=1:
            continue
        low=min(v,row.low)
        high=max(row.high,v.peak(k))
        if high.rules_out(low,6):
            continue
        for l in range(1,k+7-row.d):
            e=row.d+l-k
            if first and e==0:
                continue
            if e<0:
                assert e==-1 and k==2 and l==1
                # A crossing would require an odd integer for 2u-v.
                assert (4*row.offset-1)%3!=0
                continue
            num=2**l*row.offset+2**e-1
            if num%3:
                continue
            E=num//3
            if E%2!=int(e>0):
                continue
            u=v.scaled(2**e,E)
            rival=max(row.rival,u.peak(l))
            if not rival.rules_out(low,72,extra):
                yield Row(v,e,E,low,high,rival)


D1=set()
def check(ratio,extra,expected):
    H=Form(F(1),F(0))
    Z=Form(F(3,2),F(1,2))
    rows=[Row(Z,0,0,H,H,H)]
    counts=[]
    for h in range(1,32):
        rows=[child for r in rows for child in advance(r,h==1,ratio,extra)]
        counts.append(len(rows))
        assert all(row.d >= 1 for row in rows)
        for row in rows:
            if row.d == 1:
                assert (h, row.old.slope, row.offset) in (
                    (2, F(4,3), 1), (5, F(256,81), 5))
        D1.update((h, row.old.slope, row.offset) for row in rows if row.d == 1)
        if not rows:
            break
    print(ratio,extra,counts,'total',sum(counts))
    assert not rows and sum(counts)==expected


if __name__=='__main__':
    check(F(9,8),187,424)
    check(F(51,50),241,316)
    print('d==1 rows seen:', sorted(D1))
