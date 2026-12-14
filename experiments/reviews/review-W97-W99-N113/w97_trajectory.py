"""Referee: test the W97 segment lemma on real integer trajectories.
For a window of a real 3x+1 trajectory set B' = min of the window (so every state is >= B'),
call a date high if x >= V' = 3^s B'(1-E). For every stretch between two high dates that has
no k consecutive low dates, check  sum_{left endpoint and interior} B'/x <= rate*h + fine
with the author's constants (valid for any B' >= 2075*2^60 since the bound scales with 1/f)."""
import random
from fractions import Fraction as Fr
B = 2075 * 2**60; N = 217976794617; E = Fr(N, 3*B)
AUTH = {(3,2):(Fr(12992281917,380000000000),Fr(120217961,3800000000)),(4,9):(Fr(14778589971,395000000000),Fr(11311081309,197500000000)),
 (5,15):(Fr(13983263473,375000000000),Fr(2933217969,50000000000)),(6,20):(Fr(27697909447,770000000000),Fr(1685426833,96250000000)),
 (7,25):(Fr(1041760313,30400000000),Fr(59436049343,760000000000))}
T = lambda x: (3*x+1)//2 if x & 1 else x//2
random.seed(7)
stats = {key: [0, 0.0, 0] for key in AUTH}
for trial in range(120):
    x = random.getrandbits(400) | (1 << 399)
    traj = [x]
    for _ in range(3000): traj.append(T(traj[-1]))
    start = random.randrange(0, 2500); win = traj[start:start + 400]
    Bp = min(win)
    for (s, k), (rate, fine) in AUTH.items():
        V = Fr(3**s * Bp) * (1 - E)
        high = [i for i, v in enumerate(win) if v >= V]
        low = [v < V for v in win]
        pre = [0.0]
        for v in win: pre.append(pre[-1] + Bp / v)   # float prefix sums; ratios checked with margin
        # every pair of high dates (a, b), not only consecutive ones, as long as no k-run of lows lies between
        for ia, a in enumerate(high):
            run = 0
            for i in range(a, len(win)):
                run = run + 1 if low[i] else 0
                if run >= k: break
                if not low[i] and i > a:
                    h = i - a
                    tot = pre[i] - pre[a]
                    bound = float(rate) * h + float(fine)
                    assert tot <= bound * (1 - 1e-9), (s, k, h, tot, bound)
                    st = stats[(s, k)]; st[0] += 1; st[1] = max(st[1], tot / bound); st[2] = max(st[2], h)
for key, (cnt, worst, hmax) in stats.items():
    print(f's={key[0]} k={key[1]}: {cnt} real stretches tested, max (sum / bound) = {worst:.4f}, longest stretch {hmax}')
print('segment lemma held on every real stretch')
