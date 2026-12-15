from itertools import product

def test(bits,sign):
    w=[1,1]
    for b in bits:
        w.extend([b,1-b,1])
    x=y=1<<len(w)
    u=1
    for j,b in enumerate(w):
        if y%2!=b:
            x+=1<<j
            y+=u
        y=(3**b*y+sign*b)//2
        u*=3**b
    values=[x]
    for b in w:
        t=values[-1]
        assert t%2==b
        values.append((3**b*t+sign*b)//2)
    return values

for sign in (1,-1):
    pos=neg=zero=0
    for mid in product(range(2),repeat=8):
        bits=(0,)+mid+(0,)
        ys=test(bits,sign)
        for j in range(1,9):
            if bits[j]:
                a,b,c=ys[3],ys[3+3*j],ys[30]
                gap=b**9-3**9*a**(9-j)*c**j
                pos+=gap>0
                neg+=gap<0
                zero+=gap==0
    print(sign,pos,neg,zero)
