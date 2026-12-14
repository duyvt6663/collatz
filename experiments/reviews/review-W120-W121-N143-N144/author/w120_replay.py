for word,mode,rev in [('322222','step','33211211'),('4222','step','332111'),
                       ('32222','turn','3211211'),('422','turn','32111')]:
    gaps=word+('1' if mode=='step' else '')
    assert sum(map(int,gaps))==sum(map(int,rev))
    assert len(rev)==len(gaps)+(1 if mode=='step' else 2)
    M=3**len(rev)
    Y=1
    for g in map(int,gaps):Y=(3*Y+1)*pow(2**g,-1,M)%M
    if mode=='turn':Y=3*Y+2
    for b in map(int,rev):
        Y,r=divmod((Y<<b)-1,3)
        assert r==0
def check(seed,word):
    x=seed
    dates={0:0}
    n=0
    for j,g in enumerate(word,1):
        assert x%2==1
        y=3*x+1
        assert (y&-y)==2**int(g)
        x=y>>int(g)
        n+=int(g)
        dates[n]=j
    assert x%2
    def walk(i,y,count):
        if i in dates:assert count<=len(word)-dates[i]
        if i:
            walk(i-1,2*y,count)
            if y%3==2:walk(i-1,(2*y-1)//3,count+1)
    walk(n,x,0)
    print(seed,x,n)

check(36107,'123222121')
check(26059,'1242121')
