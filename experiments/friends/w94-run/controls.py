"""Actual integer tests, independent of all C++ searches and pruning tables."""
from subprocess import check_output
from collections import Counter

def step(y,s):
    return (3*y+s)//2 if y%2 else y//2

def max_ratio(y, budget, s):
    # Walk every integral inverse edge up to depth 12. No ternary table.
    todo=[(y,0,0)]
    best=1<<12
    while todo:
        z,r,h=todo.pop()
        best=max(best,3**r << (12-h))
        if h<12:
            todo.append((2*z,r,h+1))
            if r<budget and (2*z-s)%3==0:
                todo.append(((2*z-s)//3,r+1,h+1))
    return best

def literal(w,s):
    # Test for a genuinely smaller merging start, including >8 odds.
    y=w
    for j in range(27):
        todo=[(y,0)]
        while todo:
            z,h=todo.pop()
            if z<w: return False
            if h<12:
                todo.append((2*z,h+1))
                if (2*z-s)%3==0: todo.append(((2*z-s)//3,h+1))
        y=step(y,s)
    return True

def check(s):
    rows=check_output(['scratch/independent',str(s)],text=True).splitlines()
    def records(tag):
        return sorted(tuple(map(int,line.split()[1:])) for line in rows if line.startswith(tag+' '))
    states=[]; drops=[]; band=0; exact=0
    stages=Counter()
    for w in range(1<<17,1<<21):
        y=w
        for j in range(26):
            y=step(y,s)
            if y<w or y>6*w: break
        else:
            band+=1
            genuine=literal(w,s)
            exact+=genuine
            y=w
            k=0
            for j in range(27):
                if j<=21:
                    a=max_ratio(y,min(k,8),s)
                    if 3**k>6<<j or ((3**k<<22)>>j)+2 < (a<<10): break
                if j>=21 and (y<<12)<w*max_ratio(y,8,s): break
                if j<26:
                    k+=y%2
                    y=step(y,s)
            else:
                states.append((w,y))
                n=26
                while n<1053 and y>=w:
                    y=step(y,s)
                    n+=1
                assert y<w
                drops.append((w,n))
                continue
            stages[j]+=1
            assert not genuine, (w,j)
    assert states==records('pass') and drops==records('drop')
    print('sign',s,'tested',15<<17,'in band',band,'filtered',len(states),
          'literal no-smaller',exact,'latest',max(n for _,n in drops),
          'states and drops agree')
    print('rejections among band survivors by step',sorted(stages.items()))

assert __debug__
for s in (1,-1):
    check(s)
for x in (1,5,17):
    y=x
    for j in range(1,100):
        y=step(y,-1)
        assert y>=x
        if y==x: break
    assert y==x
    print('minus minimum',x,'period',j)
