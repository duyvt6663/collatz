"""The first shortcut for a word of odd gaps in {1,2}. Python 3."""


def first_win(limit):
    # (time excess, additive offset) -> all witnesses in inverse order.
    layer = {(0, 0): [((), ())]}
    for n in range(1, limit+1):
        nxt = {}
        wins = []
        for (h,c), paths in layer.items():
            if h == 0 and c % 3 == 1:
                wins.extend((g+(2,),a+(1,),c) for g,a in paths)
            for t in (1,2):
                # h+s-t <= limit-n-1 needed for a later win
                for s in range(1, limit-n-h+t):
                    k = h+s-t
                    if k < 0: continue
                    num = (c<<s)+(1<<k)-1
                    if num % 3: continue
                    state = (k, num//3)
                    if state == (0,0): continue # discard common initial steps
                    nxt.setdefault(state,[]).extend((g+(t,),a+(s,)) for g,a in paths)
        if wins:
            return n,sorted(wins)
        layer = nxt
    return None


def invert(word,z):
    for t in word:
        z,r = divmod((z<<t)-1,3)
        assert r==0 and z>0 and z%2==1
    return z


def forward(n):
    return (3*n+1)//2 if n%2 else n//2


def replay():
    n,wins = first_win(16)
    assert n==16 and len(wins)==4
    for g,a,c in wins:
        assert c==4 and sum(a)==sum(g)-1
        # Unique endpoint residue modulo 3^16 for the given odd gaps.
        mod = 3**len(g)
        z = 0
        for t in reversed(g):
            z = ((3*z+1)*pow(2,-t,mod))%mod
        x = invert(g,z or mod)
        y = invert(a,z or mod)
        assert 2*y==x+5 and forward(x)==3*y-7
        u,v=x,y
        for _ in range(sum(g)):u=forward(u)
        for _ in range(sum(a)):v=forward(v)
        assert u==v==(z or mod)
        print(''.join(map(str,g[::-1])), ''.join(map(str,a[::-1])), x,y,u)


def short_control():
    from functools import lru_cache
    @lru_cache(None)
    def maximum(x,n):
        if n==0:return 0
        m=maximum(2*x,n-1)
        if x%3==2:m=max(m,1+maximum((2*x-1)//3,n-1))
        return m
    steps=12
    for x in range(1,2**steps,2):
        bits=[]
        for _ in range(steps):
            bits.append(x%2)
            x=forward(x)
        actual=all(maximum(x,steps-i)==sum(bits[i:]) for i in range(steps))
        assert actual==('00' not in ''.join(map(str,bits)))
    print('Direct all-suffix control passed for',2**(steps-1),'odd starts')


if __name__=='__main__':
    replay()
    short_control()
