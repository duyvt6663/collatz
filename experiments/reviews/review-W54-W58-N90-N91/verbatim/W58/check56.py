"""Replay control and carry checks, then search for any stronger shorter path."""
from itertools import product
from switch56 import endpoint,shortcut,digits

def follow(z,n):
    for _ in range(n):
        z=(3*z+1)//2 if z%2 else z//2
    return z

def mixed(word):
    bits=''.join(digits[a] for a in word)
    B=0
    for i,t in enumerate(bits):
        if t=='1':B=3*B+(1<<i)
    return -B*pow(9**len(word),-1,1<<len(bits))%(1<<len(bits))

def check():
    count=0
    for t in product('AB',repeat=10):
        tail=''.join(t)
        if 'AA' in tail:continue
        w='AAAB'+tail
        _,X=endpoint(w)
        assert shortcut(X,len(w)) is None
        count+=1
    assert count==144
    W='AAAA'+'B'*9+'AABB'
    x,X=endpoint(W)
    assert shortcut(X,len(W)) is not None
    for q in range(101):
        for letter in 'AB':
            w=letter*q+W
            for k in range(3):
                z=mixed(w)+(k<<(3*len(w)))
                x=follow(z,3*q)
                y=(x+3)//2
                assert follow(y,50)==follow(z,3*q+51)
                if letter=='A':
                    t=((z+5)>>(q+1))-1
                    assert 0<t<z and (t+1)%(1<<(2*q))==0 and follow(t,2*q)==y
                else:
                    assert (y+2)%9**q==0 and (y+2)*2*8**q==9**q*(z+7)
    print(count,'tails, control found, 606 approaches checked')

if __name__=='__main__':check()
