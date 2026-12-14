
# Independent check of W122's two numerical examples (review-W122-W123-N148).
def T(x): return (3*x+1)//2 if x%2 else x//2
def path(x,n):
    xs=[x]
    for _ in range(n): xs.append(T(xs[-1]))
    return xs
def gaps(xs):
    od=[i for i in range(len(xs)-1) if xs[i]%2]
    return [b-a for a,b in zip(od,od[1:])], od
for seed,n in [(325791,21),(462751,22)]:
    xs=path(seed,n); X=xs[-1]; A=sum(x%2 for x in xs[:-1])
    g,od=gaps(xs)
    print('seed',seed,'n',n,'X',X,'A',A,'gaps',g,'odd dates',od)
    print('  parities',''.join(str(x%2) for x in xs))
    print('  min prefix multiplier', min(3**sum(x%2 for x in xs[:j])/2**j for j in range(1,n+1)))
    print('  X/P =',X*2**n/3**A,' w+2 =',seed+2)
    # brute force: every start y <= w+1, run to 1, record visits to X (independent of the author's induction)
    hits=[]
    for y in range(1,seed+2):
        z=y; t=0
        while z!=1:
            if z==X: hits.append((y,t))
            z=T(z); t+=1
            assert t<5000
        if z==X: hits.append((y,t))
    print('  starts <= w+1 visiting X (start,time):',hits)
    # local losses: odd date i loses if some competitor reaches x_{i+k} in k steps with more odds, any k<=n-i
    loss=[]
    for i in range(n):
        if xs[i]%2==0: continue
        for k in range(1,n-i+1):
            lvl={xs[i+k]:0}
            for _ in range(k):
                nx={}
                for y,m in lvl.items():
                    nx[2*y]=m
                    if y%3==2: nx[(2*y-1)//3]=m+1
                lvl=nx
            if max(lvl.values())>sum(x%2 for x in xs[i:i+k]):
                loss.append((i,k)); break
    print('  losing odd dates (date, shortest window):',loss)
xs=path(325791,21)
print('date 18 state',xs[18],'rival',(xs[18]-2)//3, 'rival 3 steps ->',path((xs[18]-2)//3,3), 'odds',[y%2 for y in path((xs[18]-2)//3,3)][:3],'actual',[x%2 for x in xs[18:21]])
v=(xs[7]-2)//3
print('date 7 state',xs[7],'rival start',v,'mod 3',v%3,'T^11(rival)==53498393',path(v,11)[-1]==53498393, 'rival meets X at step', path(v,14)[-1]==xs[21])
print('rival path vs actual relation x=3v+2 on dates 7..18:', all(xs[7+k]==3*path(v,11)[k]+2 for k in range(12)))
