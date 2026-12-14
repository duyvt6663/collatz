"""Realize any future word, allowing the bit length to vary."""
from decode import lift


def endpoint(k):
    assert k>=8 and k%2==0
    return (7*3**(k-2)+1)//8


def construct(w,n):
    assert 0<=w<1<<n
    r=lift(w,n)
    k=8+2*n
    for i in range(n):
        mod=1<<(i+1)
        actual=(7*pow(3,k-2,8*mod)+1)//8%mod
        if actual!=r%mod:
            k+=2<<i
    return k


if __name__=='__main__':
    for pattern in ('1','00000000','11111111','11011101110101111111011111111111111'):
        print(pattern,construct(int(pattern[::-1],2),len(pattern)))
