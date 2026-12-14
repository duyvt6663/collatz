from random import Random



def gain(k,u,a=3,sign=1):
    v=u
    m=None
    for _ in range(k):
        v=(a*v+sign)//2 if v&1 else v//2
        if v<=u:return 0
        if m is None or v<m:m=v
    return m-u


def sample(k,j,n,seed):
    rng=Random(seed)
    L=1<<(k+j)
    data=[]
    while len(data)<n:
        u=rng.randrange(L+3,2*L,4)
        if not u%3:continue
        g=gain(k,u)
        if g:data.append((u,g))
    return data
