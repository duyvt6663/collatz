"""A word with a shorter surviving path to the same endpoint is dominated
when its input exceeds a/3. Keep the shortest witness for each endpoint class."""
from dataclasses import dataclass
from functools import lru_cache

@dataclass(frozen=True)
class Word:
    n:int
    r:int
    a:int
    B:int
    def key(self):
        return self.a, self.B*inverse(self.n,self.a)%(3**self.a)

@lru_cache(None)
def inverse(n,a):
    return pow(2**n,-1,3**a)

def layers(cap):
    prev=[Word(0,0,0,0)]
    # Each item carries a witness at an earlier depth if one exists.
    seen={}
    for n in range(1,cap+1):
        step=1<<(n-1)
        current=[]
        for w in prev:
            for r in (w.r,w.r+step):
                odd=((3**w.a*r+w.B)//step)%2
                a=w.a+odd
                if 3**a>2*step:
                    current.append(Word(n,r,a,3*w.B+step if odd else w.B))
        info=[(w,seen.get(w.key())) for w in current]
        yield n,info
        for w in current:seen.setdefault(w.key(),w)
        prev=current

def dominators(n,words):
    for w,v in words:
        if v is not None and v.n<n:yield w,v

if __name__=='__main__':
    rejected=set()
    for n,words in layers(21):
        rejected={r+b for r in rejected for b in (0,1<<(n-1))}
        new={w.r for w,v in dominators(n,words)}
        live={w.r for w,v in words}
        rejected=(rejected&live)|new
        initial=0
        for r in live:
            q=r+1
            k=(q&-q).bit_length()-1
            if k>=3 and k+2<=n and (3**k*(q>>k)-1)%4==0:initial+=1
        print(n,len(live),initial,len(new),len(rejected),len(live)-len(rejected))
