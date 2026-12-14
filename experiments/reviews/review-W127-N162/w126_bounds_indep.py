# Quantitative side of W126's mask estimate, independently:
# (1) binomial residue mass: max_c P(Bin(n,q) = c mod m) <= 1/m + 2 max pmf;
# (2) the exact auxiliary-model value E[e^{-J}] for one long run, versus 4((1+1/e)/2)^h and e^{-h/10};
# (3) the arithmetic of D, K, M.
import math
q = math.log(2)/math.log(3)

def pmf(n):
    out = [0.0]*(n+1); lp = [math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1)+k*math.log(q)+(n-k)*math.log(1-q) for k in range(n+1)]
    return [math.exp(v) for v in lp]

worst = 0.0
for n in [5, 10, 20, 50, 100, 300, 1000, 3000]:
    p = pmf(n); mx = max(p)
    for m in [2, 4, 8, 16, 32, 64, 128, 256]:
        cl = [sum(p[k] for k in range(c, n+1, m)) for c in range(m)]
        excess = max(cl) - 1/m
        worst = max(worst, excess/(2*mx))
print("(1) max over n,m of (class mass - 1/m)/(2 max pmf):", round(worst, 4), "(<= 1 needed)")

def T(x): return x//2 if x % 2 == 0 else (3*x+1)//2
def word(x, h):
    w = 0
    for i in range(h):
        w |= (x & 1) << i; x = T(x)
    return w
print("(2) h, n, E[e^-J] (u=1), 4((1+1/e)/2)^h, e^(-h/10)")
for h in range(3, 11):
    mod = 2**h; m2 = 2**(h-2)
    for n in [max(1, h), 50, 1000]:
        p = pmf(n)
        cls = [sum(p[k] for k in range(c, n+1, m2)) for c in range(m2)]
        E = 0.0
        for x in range(mod):                     # x runs over residues = actual words, each word once
            W = word(x, h); pw = q**bin(W).count('1') * (1-q)**(h - bin(W).count('1'))
            for c in range(m2):
                z = pow(3, c, mod)               # z_out = 3^a u with u = 1
                J = bin(W ^ word(x - z, h)).count('1')
                E += pw * cls[c] * math.exp(-J)
        print(h, n, round(E, 5), round(4*((1+math.exp(-1))/2)**h, 5), round(math.exp(-h/10), 5))

R = 1e6
print("(3) 450000*5*ln2 =", round(450000*5*math.log(2)), "< 2,000,000")
