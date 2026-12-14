# Check N161's grid claims and the weighted-word lemma on small k (reviewer's own code).
import math, random
from fractions import Fraction as F
random.seed(161)
L2_3 = math.log2(3)
delta = 53*math.log2(1.5) - 31
# 1. grid moves: j=floor(53 log2 R): even -> j-53 exactly; odd -> j+31 or j+32; extra jumps <= delta*a+1;
#    number of distinct schedules over the initial fractional part <= k+1.  Exact arithmetic via integers:
#    53*log2(R) = 53*(A log2 3 - i) + 53*log2(R0); track with high-precision Fractions of log2 3.
from decimal import Decimal as Dm, getcontext
getcontext().prec = 60
L23 = F(str((Dm(3).ln()/Dm(2).ln())))
bad = 0; maxextra_ratio = 0
for trial in range(2000):
    theta = F(random.randrange(10**12), 10**12) + random.randrange(0, 400)   # 53*log2 R0 >= 0
    k = random.randrange(20, 400); a = 0; extra = 0
    x = theta; j = math.floor(x)
    for i in range(k):
        b = random.random() < 0.63
        x2 = x + (53*(L23-1) if b else -53)
        j2 = math.floor(x2)
        if b:
            a += 1
            if j2 - j not in (31, 32): bad += 1
            extra += (j2 - j == 32)
        elif j2 - j != -53: bad += 1
        x, j = x2, j2
    if extra > delta*a + 1: bad += 1
print("grid move / extra-jump violations in 2000 random words:", bad)
# number of schedules as the initial fractional part varies (k odd decisions)
for k in [10, 50, 200]:
    scheds = set()
    for s in range(20000):
        th = s/20000
        sched = tuple(math.floor(th + m*delta) - math.floor(th + (m-1)*delta) for m in range(1, k+1))
        scheds.add(sched)
    print("k=%d odd steps: %d distinct schedules (claim <= k+1)" % (k, len(scheds)))
# 2. weighted-word lemma: sum over legal words of q^a r^(k-a) A^(-delta a -1) exp(-sum phi(j_i)) <= rho^k max f/min f
#    test with a small explicit f satisfying the two inequalities (computed by power iteration, rho, A measured).
q = math.log(2)/math.log(3); r = 1-q
lam = 0.1; Jt = 600
phi = lambda j: min(1.0, lam*2**(j/53))
f = [1.0]*(Jt+1)
for _ in range(400):
    g = [math.exp(-phi(j))*(q*f[min(j+31,Jt)] + (r*f[j-53] if j>=53 else 0)) + f[j] for j in range(Jt+1)]
    m = max(g); f = [x/m for x in g]
fx = lambda j: f[min(j, Jt)] if j >= 0 else 0.0
rho = max((q*fx(j+31) + r*fx(j-53))/(math.exp(phi(j))*fx(j)) for j in range(Jt+54))
A = max(max(f[j+1]/f[j] for j in range(Jt)), 1.0)
worst = 0; worst2 = 0
for j0 in [0, 10, 60, 200]:
    for th in [0.0, 0.5, 0.999]:
        for k in [20, 60, 120]:
            # DP over (j, a): mass of words, extra jumps decided by theta
            dp = {(j0, 0): 1.0}
            for i in range(k):
                nd = {}
                for (j, a), w in dp.items():
                    wphi = w*math.exp(-phi(j))
                    jump = 31 + (math.floor(th + (a+1)*delta) - math.floor(th + a*delta))
                    nd[(j+jump, a+1)] = nd.get((j+jump, a+1), 0) + wphi*q
                    if j - 53 >= 0: nd[(j-53, a)] = nd.get((j-53, a), 0) + wphi*r
                dp = nd
            total = sum(w*A**(-delta*a-1) for (j, a), w in dp.items())
            worst = max(worst, total/(rho**k*max(f)/min(f)))
            # sharper telescoped form: sum w * A^(-#extra) * f(j_end) <= rho^k f(j0)
            tele = sum(w*A**(-(math.floor(th + a*delta) - math.floor(th)))*fx(j) for (j, a), w in dp.items())
            worst2 = max(worst2, tele/(rho**k*fx(j0)))
print("weighted-word lemma: max of (word weight sum)/(rho^k max f/min f) = %.2e (claim <= 1); rho=%.5f A=%.4f" % (worst, rho, A))
print("telescoped form: max of sum w A^-extra f(end) / (rho^k f(j0)) = %.6f (claim <= 1)" % worst2)
