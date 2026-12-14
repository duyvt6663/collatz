from math import lcm
from regions65 import numerator, lift

def stage(a):
    bits = []
    for i in range(a*(a+1)):
        bits.extend([1,0,int(i%a==0),0,1,0,int(i%(a+1)!=0),0])
    return bits

def controls(a):
    w = stage(a)
    x = [b if i%8<4 else 0 for i,b in enumerate(w[:8*a])]
    y = [b if i%8>=4 else 0 for i,b in enumerate(w[:8*(a+1)])]
    u,v = (9**len(b)-8**len(b) for b in (x,y))
    q = lcm(u,v)
    h = numerator(x)*(q//u) + numerator(y)*(q//v)
    out = []
    for e in w:
        out.append(h)
        h,rem = divmod(9*h-e*q,8)
        assert rem==0
    assert h==out[0]
    return out

def longest(e):
    best = 0
    for p in range(1,len(e)):
        last = None
        run = 0
        for x,y in zip(e,e[p:]):
            value = x^y
            run = run+1 if last==value else 1
            last = value
            best = max(run,best)
    return best

if __name__=='__main__':
    e = []
    print('a prefix_length longest_run prefix_octal_length')
    for a in (4,8,16,32):
        e += stage(a)
        print(a,len(e),longest(e),(lift(e).bit_length()+2)//3,flush=True)
