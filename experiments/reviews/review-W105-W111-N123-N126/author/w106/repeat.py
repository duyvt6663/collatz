"""Check the integer identity separately from the asymptotic argument."""
from itertools import product
from math import prod

def numerator(word):
    return sum((1<<i)*3**sum(word[i+1:]) for i,e in enumerate(word) if e)

def odd_part(d):
    d=abs(d)
    if d==0:
        return 1
    for a in [2,3]:
        while d%a==0:
            d//=a
    return d

def path(word,x):
    for i,e in enumerate(word):
        x=3**e*x+e*(1<<i)
    return x

def check(v,w,holes,x,y):
    assert len(v)==len(w) and sum(v)==sum(w)
    total=3**sum(v)*(y-x)
    for a,b in holes:
        assert sum(w[a:b])==sum(v[a:b])
        d=numerator(w[a:b])-numerator(v[a:b])
        aux=(1<<a)*3**sum(v[b:])*d
        assert odd_part(aux)==odd_part(d)
        assert abs(d)<=3**(b-a)-2**(b-a)
        total+=aux
    assert total==path(w,y)-path(v,x)

def blocks(ls):
    return tuple(e for L in ls for e in ([1]*(L+1)+[0,1,0,0]))

def example(A,B,C,D):
    E=B[::-1]
    prefix=blocks(A+B+C+D)
    v=blocks(A+B+C)
    w=blocks(A+E+C)
    bits=prefix+w
    modulus=1<<len(bits)
    seed=(-numerator(bits)*pow(3**sum(bits),-1,modulus))%modulus or modulus
    z=seed
    for i,e in enumerate(bits):
        if i==len(prefix):
            y=z
        assert z%2==e
        z=(3**e*z+e)//2
    a=len(blocks(A))
    b=a+len(blocks(B))
    check(v,w,[(a,b)],seed,y)
    assert path(w,y)==z<<len(w)
    assert numerator(v[a:b])<2*3**sum(v[a:b])

if __name__=="__main__":
    tests=0
    for bits in product([0,1],repeat=14):
        v=bits[:8]
        w=bits[8:11]+v[3:5]+bits[11:]
        if sum(v[:3])==sum(w[:3]) and sum(v[5:])==sum(w[5:]):
            check(v,w,[(0,3),(5,8)],17,41)
            tests+=1
    print("balanced comparisons", tests)
    for r in range(1,7):
        example([8,9]*r,[8,9,9]*r,[9,8]*r,[9,9,8]*r)
    assert 2**158496 < 3**100000 < 2**158497
    assert 230*100000-139*158497 > 9689*100
    assert 10*(10*158496-13*100000)>28*100000
    print("six realizations and rational estimates passed")
