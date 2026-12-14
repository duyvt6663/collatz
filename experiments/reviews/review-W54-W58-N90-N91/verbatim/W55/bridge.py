"""Direct replay of both equal-count examples by individual steps."""
from meeting import walk
examples=[(431420699,31,13481895,26),(829140193501179,51,414570096750591,50)]

def report(x,n):
    digits=''
    start=x
    numerator=1
    for j in range(1,n+1):
        digits+=str(x%2)
        if x%2:
            numerator*=3
            x=3*x+1
        x//=2
        assert numerator>1<<j
    print(start,n,digits,walk(start,n))
    return x,numerator

if __name__=='__main__':
    for z,n,y,m in examples:assert report(z,n)==report(y,m)
