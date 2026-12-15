def T(x):
    return (3*x+1)//2 if x%2 else x//2

def offset(w):
    d=0
    for i,c in enumerate(w):
        d=3*d if c=='1' else d+(1<<i)
    return d

def compare(Y,N):
    layer=range(1,Y+1)
    seen=set()
    # Every state at most Y is present initially.
    first={}
    for i in range(1,N+1):
        layer={y for u in layer if (y:=T(u))>Y and y not in seen}
        first.update(dict.fromkeys(layer,i))
        seen.update(layer)
    counts=[0,0]
    for m in range(10,(Y+1).bit_length()):
        for d in range(1,((Y+1)>>m)+1,2):
            x=(d<<m)-1
            if 3*(x+1)<=2*(Y+1):continue
            z=d*3**m-1
            w=''
            for n in range(m+1,N+1):
                w+=str(z%2)
                z=T(z)
                e=w.count('0')
                if 3*e+7>m:break
                # Compare the affine offsets of all words with more odds.
                assert len(w)<=16
                match=any(v.bit_count()>w.count('1') and
                          offset(format(v,'0%db'%len(w)))==offset(w)
                          for v in range(1<<len(w)))
                assert (first.get(z,0)<n)==match,(Y,x,n,w)
                assert not match or offset(w)>=3**(1+w.count('1'))
                counts[int(match)]+=1
    return counts

def check_special():
    w='01000001'
    alt=[format(v,'08b') for v in range(256) if v.bit_count()>w.count('1')
         and offset(format(v,'08b'))==offset(w)]
    m=25
    # Find the odd residue specifying w.
    for d in range(1,257,2):
        z=3**m*d-1
        parity=''
        for i in range(8):
            parity+=str(z%2)
            z=T(z)
        if parity==w:break
    assert parity==w
    t=alt[0].count('1')-w.count('1')
    u=(d<<(m-t))-1
    x=(d<<m)-1
    v=u
    for i in range(m-t+8):v=T(v)
    assert v==z and u<x
    print(w,alt,t,offset(w),x,u,z)
if __name__=='__main__':
    for Y in (65536,100000,262144,524288):
        print(Y,compare(Y,35))
    check_special()
