# Independent check of N150 (referee, 14 Dec 2026). Does not reuse the author's helpers.
# Seeds are built by forward bit-fixing (no closed-form coefficient), rivals and
# optimality are tested by a pruned inverse search written from scratch.
import sys, random
sys.setrecursionlimit(10000)
U='1110110110110110110110101010101101111'
V={6:'1101001111111111111111101011011000000',
   4:'1010111111111111111111100011011000000',
   5:'0110111111111111111111100011011000000'}
T=lambda x:(3*x+1)//2 if x&1 else x//2
def seed_for(word, mod3=None, mod27=None):
    # smallest x>0 with parity word 'word' (bit-by-bit lifting), then CRT for mod 27 / mod 3
    x=0
    for i in range(len(word)):
        y=x
        for j in range(i): y=T(y)
        if (y&1)!=int(word[i]): x+=1<<i
    m=1<<len(word)
    if mod27 is not None:
        while x%27!=mod27: x+=m
    elif mod3 is not None:
        while x%3!=mod3: x+=m
    return x
def traj(x,n):
    xs=[x]
    for _ in range(n): xs.append(T(xs[-1]))
    return xs
def best_odds(y, n, target):
    # True iff some positive start reaches y in <= n steps using >= target odd steps
    # (inverse search: y->2y always; y->(2y-1)/3 if y%3==2), pruned.
    stack=[(y,n,target)]
    while stack:
        z,s,t=stack.pop()
        if t<=0: return True
        if t>s: continue
        stack.append((2*z,s-1,t))
        if z%3==2: stack.append(((2*z-1)//3,s-1,t-1))
    return False
def max_odds(y,n):
    lo=0
    while best_odds(y,n,lo+1): lo+=1
    return lo
out=[]
random.seed(1)
# example in the text
x=711071541927; z=237023847307
assert x==3*z+6
w=U+'00'; xs=traj(x,39); zs=traj(z,39)
assert ''.join(str(v&1) for v in xs[:39])==w
assert ''.join(str(v&1) for v in zs[:39])==V[6]+'01'
assert xs[39]==zs[39]==1095909861719 and all(a!=b for a,b in zip(xs[:39],zs[:39]))
print('example k=0 ok: x, rival, endpoint as stated')
mult_fail=0
for k in list(range(0,9))+[12,20,30,45]:
    word=U+'1'*k+'00'; N=len(word); A=word.count('1')
    for c in (4,5,6):
        for m27 in [r for r in range(27) if r%3==c%3]:
            if k>12 and m27 not in (c%3, 8 if c==5 else c%3): continue
            x=seed_for(word,mod27=m27)
            xs=traj(x,N)
            assert ''.join(str(v&1) for v in xs[:N])==word
            # rival
            assert (x-c)%3==0 and x>c
            z=(x-c)//3; zs=traj(z,N)
            assert ''.join(str(v&1) for v in zs[:N])==V[c]+'1'*k+'01'
            assert zs[N]==xs[N] and all(a!=b for a,b in zip(xs[:N],zs[:N]))
            # prefix multipliers > 1
            o=0
            for i in range(1,N+1):
                o+=xs[i-1]&1
                assert 3**o>2**i
            # 4 mod 6 inputs: only the last date
            assert [i for i in range(N) if xs[i]%6==4]==[N-1]
            # first loss exactly at the final step (equal-time test)
            dates = range(1,N+1) if k<=8 else list(range(N-6,N+1))
            o=0; oc=[0]
            for i in range(N): o+=xs[i]&1; oc.append(o)
            for i in dates:
                lose=best_odds(xs[i],i,oc[i]+1)
                assert lose==(i==N), (k,c,m27,i)
            gain=max_odds(xs[N],N)-oc[N]
            exp=2 if x%9==8 else 1
            assert gain==exp,(k,c,m27,gain)
            # stronger (multiplier) notion: a shorter rival with the same odd count?
            if k<=8:
                for i in range(1,N):
                    if best_odds(xs[i],i-1,oc[i]): mult_fail+=1; break
    out.append(k)
print('k values checked:',out)
print('seed classes where some proper prefix loses to a SHORTER rival with equal odds:',mult_fail)
