"""Finite certificate for the anti-22 theorem and the first anti-222 obstruction."""
from itertools import product

def shortest(limit):
    # Read the actual and rival inverse gaps from the common endpoint.
    layer = {(0,0,0): ('','',1)}
    for n in range(1,limit+1):
        nxt = {}
        ans = []
        for (h,c,r),(g,a,b) in layer.items():
            if h==0 and c%3==1 and r<2:
                ans.append(('2'+g,'1'+a,c,b))
            for t in (1,2):
                rr = 0 if t==1 else r+1
                if rr>2:
                    continue
                for s in range(1,limit-n-h+t):
                    k = h+s-t
                    if k<0:
                        continue
                    d,m = divmod((c<<s)+(1<<k)-1,3)
                    if m or (d,k)==(0,0):
                        continue
                    key = (k,d,rr)
                    j = nxt.get(key,('','',0))[2]
                    nxt[key] = (str(t)+g,str(s)+a,b+j)
        if ans:
            return n,ans
        layer = nxt

def seed(word):
    value = 1
    for t in map(int, word[::-1]):
        value = (value*(1<<t)-1)*pow(3,-1,2<<sum(map(int,word)))%(2<<sum(map(int,word)))
    return value

def run(word,x):
    for t in map(int,word):
        assert x%2
        x,r = divmod(3*x+1,1<<t)
        assert r==0 and x%2
    return x

def finite():
    checked = 0
    for x in range(3,2**14,2):
        z = x
        word = ''
        path = []
        for _ in range(14):
            path.append(z)
            if z%2==0:
                word+='0'
                z//=2
            else:
                word+='1'
                z=(3*z+1)//2
        if '00' in word or '1010' in word or z%2==0:
            continue
        layer = {z:0}
        for j in reversed(range(len(path))):
            layer = {**{2*y:c for y,c in layer.items()},
                     **{(2*y-1)//3:c+1 for y,c in layer.items() if y%3==2}}
            best = max(layer.values())
            wins = {y for y in layer if layer[y]==best}
            z = path[j]
            assert z in wins and wins <= {z,z+1} and (z%2==0 or wins=={z})
            checked += 1
    print("individual date checks", checked)

if __name__=='__main__':
    n,answers = shortest(21)
    assert n==21 and len(answers)==1
    g,a,c,b = answers[0]
    assert (c,b)==(4,1) and '222' not in g
    x = seed(g)
    y = (x+5)//2
    assert run(g,x)==run(a,y)
    print(n,g,a,x,y,run(g,x))
    finite()
