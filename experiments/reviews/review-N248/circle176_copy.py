"""Replay the periodic near-balanced examples with integer arithmetic only."""
from math import gcd

def example(p,h):
    assert gcd(p,h)==1 and h>=16
    assert 2**h<3**p and (3**p)**h < 3*(2**h)**h
    S=[(p*i+h-1)//h for i in range(2*h+1)]
    bits=[b-a for a,b in zip(S,S[1:])]
    assert set(bits)=={0,1} and bits[:h]==bits[h:]
    D=1<<(2*h)
    c=0
    for i,b in enumerate(bits):
        if b:c=3*c+2**i
    x=4*h*D+((-c*pow(3**(2*p),-1,D))%D)
    yy=[x]
    for b in bits:
        assert yy[-1]%2==b
        yy.append((3*yy[-1]+1)//2 if b else yy[-1]//2)
    assert min(yy[1:])>x and max(yy)<4*x and len(set(yy))==len(yy)
    vals=[(yy[i+h]<<h)-3**p*yy[i] for i in range(h)]
    width=1<<h
    def count_centers(v):
        ans=0;right=-1
        for c in sorted(v):
            if c>right:
                ans+=1;right=c+width
        return ans
    ctr=count_centers(vals)
    order=sorted(range(h),key=lambda i:(-p*i)%h)[::128]
    assert all(vals[j]>vals[i]+width for i,j in zip(order,order[1:]))
    assert ctr>=(h+127)//128
    errors=[yy[h]*yy[i]-x*yy[i+h] for i in range(h)]
    assert all(0<=10*u<9*x for u in errors)
    assert all(abs(20*u-9*x)<=9*x for u in errors)
    print(p,h,x.bit_length(),ctr,max(yy)/x,max(errors)/x)
if __name__=='__main__':
    for p,h in [(12,19),(53,84),(359,569),(665,1054)]:
        example(p,h)
