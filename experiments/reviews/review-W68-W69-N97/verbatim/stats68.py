import json
from cost68 import cheap
from statistics import mean, median
from math import gcd,log
from collections import Counter,defaultdict

def rows():
    data=defaultdict(list)
    starts={}
    for line in open('batch68.jsonl'):
        n,u,j,e,ans=json.loads(line)
        assert len(e)==n and not any(a*b for a,b in zip(e,e[1:]))
        if not j:
            v=int(u)+1
            for x in e:
                assert x==v%8
                v=9*v//8
            starts[u]=n
        r=[]
        for (a,c,d),k in zip(ans,(0,1,2)):
            assert c[-1]>0 and len(c)==a+1 and gcd(*c)==1
            assert len(d)<=(4 if k else 0) and sum(i-1 not in d for i in d)<=k
            assert all(i in d or not sum(x*y for x,y in zip(c,e[i:])) for i in range(n-a))
            r.append(a)
        b=sum(map(abs,ans[2][1]))
        q=cheap(e,4,2,False)
        z=cheap(e,4,2,True)
        assert r[2]<=q<=z
        assert b>2 or r[2]==q
        assert r[0]>=r[1]>=r[2]
        data[n].append(r+[r[0]-r[2],r[1]-r[2],log(b,9),q,z,int(q==r[2]),sum(e)])
    for n,L in data.items():
        assert len(L)==65 and len(set(t[-1] for t in L))==1
    return data,list(starts.values())

if __name__=='__main__':
    data,uniq=rows()
    for n,L in data.items():
        print(n,' '.join('%g/%.2f'%(col[0],mean(col[1:])) for col in zip(*L)))
    for ns in (list(data),uniq,[x for x in uniq if x>=40],[x for x in uniq if x!=30]):
        print('group',len(ns),ns)
        for i,label in enumerate(['r0','r1','r2','gain','gain2','logB','cheap','anchored','at min']):
            x=[data[n][0][i] for n in ns]
            y=[[t[i] for t in data[n][1:]] for n in ns]
            z=sum(y,[])
            diff=[a-mean(b) for a,b in zip(x,y)]
            print(label,'%.3f %.3f diff %.3f meddiff %.3f lower/equal/higher %d/%d/%d midrank %.3f'%(mean(x),mean(z),mean(diff),median(diff),sum(a<median(b) for a,b in zip(x,y)),sum(a==median(b) for a,b in zip(x,y)),sum(a>median(b) for a,b in zip(x,y)),mean((a>b)+.5*(a==b) for a,Y in zip(x,y) for b in Y)))
    for n in (29,30,54,56,57):
        print(n,[(X[0],sum(x<=X[0] for x in X[1:]),median(X[1:])) for X in zip(*data[n])])
