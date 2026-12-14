def path(x,n):
    bits=''
    p=q=1
    for _ in range(n):
        e=x%2
        bits+=str(e)
        x=(3*x+1)//2 if e else x//2
        p*=3 if e else 1
        q*=2
        if p<=q:break
    return bits,p>q

u=1757005233341168997617774376331015505287
v=u
word=''
for _ in range(57):
    e=(-v)%8
    assert e<2 and (e or not word.endswith('A'))
    word+='AB'[e]
    v=(9*v+e)//8
x=2*u-5
y=(3*x+1)//4
bits,ok=path(y,169)
assert word[0]=='B' and ok and bits=='1'+''.join('110' if z=='A' else '101' for z in word[1:])
m=next(i for i in range(1,y+1) if path(i,169)[1])
assert m==381727 and path(m,169)[0][:4]=='1111'
print(y,m,bits[:7],path(m,169)[0][:7])
