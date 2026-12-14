import re
def match(bits):
    m=re.search(r'(001010|0101010)1+01$', ''.join(map(str,bits)))
    return (m.start(),7 if m[1]=='001010' else 5) if m else None
from collections import Counter
def T(x):return (3*x+1)//2 if x%2 else x//2
def path(x,n):
    a=[x]
    for _ in range(n):a.append(T(a[-1]))
    return a
def test(y,c):
    n=len(y)-1
    b=[v%2 for v in y[:-1]]
    for j in range(1,n+1):
        layers={y[j]:0}
        for i in reversed(range(j)):
            layers={**{2*v:h for v,h in layers.items()},**{(2*v-1)//3:h+1 for v,h in layers.items() if v%3==2}}
            score=max(layers.values())
            assert score==sum(b[i:j])
            for x,h in layers.items():
                if h!=score:continue
                p=path(x,j-i)
                if p[-2]==y[j-1]:continue
                gap=[0]
                for u,v in zip(p[:-1],b[i:j]):gap.append(gap[-1]+u%2-v)
                if max(gap)==2:
                    assert match(b[i:j]),(b[i:j],gap)
                    t,delta=match(b[i:j])
                    v=y[i+t]
                    if delta==7:
                        assert p[t]==v+7
                    else:
                        assert p[t] in (v+5,3*v+16)
                    assert p[t+1]==T(v+delta)
                    c[delta,p[t]==v+delta]+=1
            hit=match(b[i:j])
            if hit and hit[0]==0:
                p=path(y[i]+hit[1],j-i)
                assert p[-1]==y[j] and p[-2]!=y[j-1]
                gap=[0]
                for u,v in zip(p[:-1],b[i:j]):gap.append(gap[-1]+u%2-v)
                assert gap[-1]==0 and max(gap)==2
                c['sufficient']+=1
def run():
    c=Counter()
    for X in range(1,513):
        layer={X:0};good={X}
        for n in range(1,21):
            prev=good
            layer={**{2*v:h for v,h in layer.items()},**{(2*v-1)//3:h+1 for v,h in layer.items() if v%3==2}}
            best=max(layer.values())
            good={v for v,h in layer.items() if h==best and T(v) in good}
            if not good:break
        else:
            prev=good
            n+=1
        test(path(next(iter(prev)),n-1),c)
    print(c)
if __name__=='__main__':run()

c=Counter()
test(path(2,40),c)
print(c)
y=path(2,40)
for i,v in [(0,519),(30,7)]:
    x=path(v,40-i)
    assert x[31-i]==11 and x[-1]==y[-1]
    assert all(u!=w for u,w in zip(x[:-1],y[i:-1]))
    d=[0]
    for u,w in zip(x[:-1],y[i:-1]):
        d.append(d[-1]+u%2-w%2)
    assert d[-1]==min(d)==0 and max(d)==2
