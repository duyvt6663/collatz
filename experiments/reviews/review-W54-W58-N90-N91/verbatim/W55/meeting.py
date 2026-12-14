"""Strictly larger multiplier on a shorter passing prefix, no more odd inputs."""
from dataclasses import dataclass
from collections import defaultdict

@dataclass(frozen=True,slots=True)
class Path:
    r:int
    n:int
    a:int
    end:int
    @property
    def B(self):return (self.end<<self.n)-3**self.a*self.r

def walk(x,n):
    p=True
    a=0
    for j in range(1,n+1):
        if x&1:
            x=3*x+1
            a+=1
        x//=2
        p=p and (3**a>1<<j)
    return x,a,p

def paths(limit):
    frontier=[Path(0,0,0,0)]
    seen=defaultdict(list)
    for n in range(1,limit+1):
        new=[]
        for w in frontier:
            for bit in (0,1):
                u=w.end+bit*3**w.a
                odd=u&1
                a=w.a+odd
                if 3**a>1<<n:
                    new.append(Path(w.r+(bit<<(n-1)),n,a,(3*u+1)//2 if odd else u//2))
        def candidates(w):
            for b in range(1,w.a+1):
                for v in seen.get((b,w.end%3**b),()):
                    if 1<<(n-v.n)>3**(w.a-b):yield v
        yield n,[(w,list(candidates(w))) for w in new]
        for w in new:seen[w.a,w.end%3**w.a].append(w)
        frontier=new

def certificates(words):
    for w,vs in words:
        for v in vs:
            k,rem=divmod(w.end-v.end,3**v.a)
            assert rem==0
            y=v.r+(k<<v.n)
            if 0<y<w.r:yield w,v,y

def census(limit):
    print('n live equal total live3 equal3 total3')
    for n,words in paths(limit):
        passed={w.r for w,_ in words}
        hits=set()
        equal=set()
        for w,v,y in certificates(words):
            hits.add(w.r)
            if v.a==w.a:equal.add(w.r)
        def count3(group):return sum(z%8==3 for z in group)
        print(n,len(passed),len(equal),len(hits),count3(passed),count3(equal),count3(hits),flush=True)

if __name__=='__main__':census(21)
