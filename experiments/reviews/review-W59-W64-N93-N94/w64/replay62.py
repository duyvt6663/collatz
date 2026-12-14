from pathlib import Path

def window(s):
    # Reconstruct the residue from right to left, using 8 = -1 mod 9.
    r=0
    for j,bit in enumerate(reversed(s),1):
        m=1<<(3*j)
        y=bit+8*r
        t=(y if j%2 else -y)%9
        r,rem=divmod(y+t*m,9)
        assert not rem and 0<=r<m
    return r

def audit():
    mask=int(Path('mask62.txt').read_text(),16)
    e=[]
    for i in range(2048):e.extend([1,0,(mask>>i)&1,0])
    n=len(e)
    v=window(e)
    assert v.bit_length()==24462
    cross=[]
    for i,b in enumerate(e,1):
        assert v%8==b
        v=(9*v-b)//8
        if v>=1<<(3*(8154+len(cross))) and len(cross)<3:cross.append(i)
    assert cross==[1,18,36] and v%8==7
    # Extend symbolically with the first A of the next group.
    e.append(1)
    out=[]
    for d in range(8154,8158):
        x=window(e[:d])
        for j in range(len(e)-d):
            y=window(e[j+1:j+d+1])
            c,r=divmod(8*y-9*x+e[j],1<<(3*d))
            assert not r
            if c:out.append((j,c));break
            x=y
    return out

if __name__=='__main__':print(audit())
