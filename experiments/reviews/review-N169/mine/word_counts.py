# (1) count of s-letter words with P=3^a/2^s >= 1 is <= 2^(beta s)   (exact, log-binomials)
# (2) count of n-letter words whose every nonempty prefix has P_j > 1, against 2^(beta n)/n^(3/2) (exact DP, scaled floats)
# (3) count of n-letter words with P >= 1/D is <= 2^(beta n) D^lambda
import math
q = math.log(2)/math.log(3)
beta = -(q*math.log2(q)+(1-q)*math.log2(1-q))
lam = math.log(q/(1-q))/math.log(3)
lg = lambda n,k: (math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1))/math.log(2)
def log2sum(xs):
    m=max(xs); return m+math.log2(sum(2**(x-m) for x in xs))
worst=-1e9
for s in range(1,3001):
    amin = math.ceil(s*q)   # 3^a >= 2^s  <=> a >= s q  (equality impossible for s>=1)
    c = log2sum([lg(s,a) for a in range(amin,s+1)])
    worst = max(worst, c-beta*s)
print("(1) max over s<=3000 of log2(#P>=1 words) - beta s = %.4f  (must be <= 0)" % worst)
for s in (100,1000,3000):
    amin = math.ceil(s*q); c = log2sum([lg(s,a) for a in range(amin,s+1)])
    print("    s=%d: log2 count - beta s = %.3f ; times s^(1/2): ratio %.3f" % (s, c-beta*s, 2**(c-beta*s)*math.sqrt(s)))
# (2) DP: f[a] = (# prefix-surviving words of length j with a odds) / 2^(beta j)
NMAX=6000
f={0:1.0}; sc=2**-beta; out=[]
checkpoints={50,100,200,400,800,1600,3200,6000}
for j in range(1,NMAX+1):
    g={}
    for a,v in f.items():
        for a2 in (a, a+1):
            if a2*math.log(3) > j*math.log(2):   # strict P_j > 1
                g[a2]=g.get(a2,0.0)+v*sc
    # drop negligible far-upper tail (relative 1e-30) to keep it fast
    f=g
    if j in checkpoints:
        tot=sum(f.values()); out.append((j, tot*j**1.5))
for j,rat in out: print("(2) n=%5d  count / (2^(beta n) n^-1.5) = %.4f" % (j,rat))
# (3) words with P >= 1/D, n=2000, D = 3^t
n=2000
for t in (1,5,20,50):
    amin = math.ceil(n*q - t)
    c = log2sum([lg(n,a) for a in range(max(0,amin),n+1)])
    bound = beta*n + lam*t*math.log2(3)
    print("(3) n=%d D=3^%d: log2 count %.2f <= log2 bound %.2f : %s" % (n,t,c,bound,c<=bound))
