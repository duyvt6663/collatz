# Sampling check of the trend in W217 (1): for the original family V = 3^m d - 1 (rho = 1/2),
# the largest |S_q + g q| over the tail (while V_q >= 2^(b-1), q <= C_* b) divided by b, for random d.
# (1) predicts that the fraction above any fixed eps tends to 0 as b grows.
import math, random
alpha = math.log2(3); g = 1 - alpha/2; Cs = alpha/(2-alpha)
def T(x): return (3*x+1)//2 if x % 2 else x//2
random.seed(11)
for b in (32, 64, 128, 256, 512, 1024):
    r = b//2; m = b - r; N = 400 if b <= 256 else 150
    devs = []; ret = 0
    for _ in range(N):
        d = random.randrange(2**(r-3), 2**(r+1))
        x = 3**m*d - 1; a = 0; worst = 0.0
        for i in range(int(Cs*b)+1):
            if x < 2**(b-1): break
            S = alpha*a - i; worst = max(worst, abs(S + g*i))
            if x % 2: a += 1
            x = T(x)
        devs.append(worst/b)
    devs.sort()
    print("b=%5d  samples=%d  median %.3f  90%% %.3f  max %.3f  frac>0.10: %.3f  frac>0.05: %.3f" % (
        b, N, devs[N//2], devs[int(0.9*N)], devs[-1], sum(v > 0.10 for v in devs)/N, sum(v > 0.05 for v in devs)/N))
