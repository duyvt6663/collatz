# Gap strings in the first column are forward. The last column is reverse.
# P ends at the indicated boundary, F goes one odd step further,
# H ends two steps into a long gap on the neighbor, E after its first step on the neighbor.
rows = [
    ('3222222',1,'P','43211211'),
    ('32222',1,'H','3321112'),
    ('32223',1,'F','5211211'),
    ('3232',1,'E','61112'),
    ('32232',1,'E','611221'),
    ('232',2,'H','14211'),
    ('2322',2,'H','124211'),
    ('232224',2,'F','31224211'),
    ('2232224',1,'F','333212211'),
    ('2232224',2,'F','722121111'),
]
def certify(word,c,mode,inverse):
    g=list(map(int,word))
    if mode=='F':g.append(1)
    if mode=='H':g.append(2)
    n=sum(g)+(mode=='E')
    m=len(g)+1
    assert len(inverse)==m and sum(map(int,inverse))<=n
    M=3**m
    y=c
    for t in g:y=(3*y+1)*pow(2**t,-1,M)%M
    if mode=='H':y+=1
    if mode=='E':y=(y+1)*pow(2,-1,M)%M
    for t in map(int,inverse):
        y,r=divmod((y<<t)-1,3)
        assert r==0,(word,c,mode,inverse)
for row in rows:certify(*row)

# Six examples verified by enumerating every inverse step at the actual endpoint.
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

for seed,word in [(37675,'12232321'),(13099,'1223241'),
                  (246571,'122322321'),(738091,'12232241'),
                  (70368744177665,'2'*22),(29320310074027,'1'+'2'*21+'1')]:
    check(seed,word)
