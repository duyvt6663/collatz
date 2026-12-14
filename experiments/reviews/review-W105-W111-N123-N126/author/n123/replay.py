X,Y='1112222','11112222222'
G=[X*i+Y+X*(6-i) for i in range(7)]
P,D=3**53,3**53-2**84
def offset(g):
    c=m=0
    for t in map(int,g):
        c=3*c+2**m
        m+=t
    return c
assert all(len(g)==53 and sum(map(int,g))==84 for g in G)
assert min((-offset(g)*pow(D,-1,2**84))%2**84 for g in G)>2**80
assert all(3**i > 2**sum(map(int,G[6][:i])) for i in range(1,54))
def run(x,n):
    w=''
    for j in range(n):
        w+=str(x%2)
        x=(3*x+1)//2 if x%2 else x//2
    return x,w
u='2222222111122222221112222111222211122221'
v='1111221211131221211211213113111114131153'
assert u in G[6]+G[0] and len(u)==len(v)==40
for g,n,x in [(u,66,137451238383767945217),(v,65,68725619191883972639)]:
    assert run(x,n)==(22647440742463882235,''.join('1'+'0'*(int(t)-1) for t in g))
assert run(251,43)[0]==1 and run(251,43)[1].count('1')==22
layer={1:0}
for j in range(1,42):
    nxt={2*x:b for x,b in layer.items()}
    nxt.update({(2*x-1)//3:b+1 for x,b in layer.items() if x%3==2})
    layer=nxt
    if j%2:assert max(layer.values())==j//2

def verify(explicit):
    H=max(map(offset,G))
    bounds=[]
    for g in G:
        row=[0]*53+[H]
        for i in range(52,-1,-1):
            row[i]=(D+row[i+1]*2**int(g[i])+2)//3
        bounds.append(row)
    todo=[(a,i,0,c) for a,g in enumerate(G) for i,t in enumerate(g) if t=='2'
          for c in range(4,(bounds[a][i+1]-1)//D+1,6)]
    assert len(todo)==390688
    seen=set()
    while todo:
        state=todo.pop()
        if state in seen:continue
        seen.add(state)
        a,i,h,c=state
        for b in (range(int(a==6),7) if i==52 else [a]):
            j=(i+1)%53
            t=int(G[b][j])
            val=3*c+1-2**h
            if val<0 or val%2:continue
            if explicit:
                choices=range(1,h+t+1)
            else:
                s=(val&-val).bit_length()-1 if val else h+t
                choices=[min(s,h+t)]
            for s in choices:
                p=h+t-s
                q,r=divmod(val,2**s)
                if r or q%2!=int(p>0):continue
                assert p or q
                if q*D<bounds[b][j+1]*2**p:todo.append((b,j,p,q))
    print(len(seen),max(h for a,i,h,c in seen))
    assert len(seen)==1911762
verify(False)
verify(True)
