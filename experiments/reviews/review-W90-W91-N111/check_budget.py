"""Sign-dependent ingredients of W90, tested on integers.
(a) Budget: if x_n >= x_0 and 3^a < 2^n then sum_{i<n} 1/(4 x_i) > n log2 - a log3
    (Collatz, all starts <= 200000, n <= 400; converging starts give real examples).
(b) Mirror 3n-1: no start <= 20000 and n <= 300 has x_n >= x_0 with 3^a < 2^n,
    so the W90 premise is empty there.
(c) W87 phase bound used for high dates: for random 81-step blocks of large
    starts and levels V, sum over states >= V of V/x_j stays below 49.83.
(d) Minima at depth K=10 among 10^6..10^6+30000 are 3 mod 4 and not 2 mod 3."""
import math, random
ln2, ln3 = math.log(2), math.log(3)
def T(x, sign=1):
    return x//2 if x % 2 == 0 else (3*x + sign)//2
ex = viol = 0
for x0 in range(2, 200001):
    x, a, s4 = x0, 0, 0.0
    for n in range(1, 401):
        s4 += 1/(4*x)
        if x % 2: a += 1
        x = T(x)
        if x >= x0 and 3**a < 2**n:
            ex += 1
            if not s4 > n*ln2 - a*ln3: viol += 1
        if x == 1: break
print(f'(a) Collatz segments with x_n >= x_0 and 3^a < 2^n: {ex}; budget violations: {viol}')
mir = 0
for x0 in range(1, 20001):
    x, a = x0, 0
    for n in range(1, 301):
        if x % 2: a += 1
        x = T(x, -1)
        if x >= x0 and 3**a < 2**n: mir += 1
print(f'(b) mirror segments with x_n >= x_0 and 3^a < 2^n: {mir}')
random.seed(7); worst = 0.0
for _ in range(3000):
    x = random.randrange(2**90, 2**100)
    st = [x]
    for _ in range(80): st.append(T(st[-1]))
    for V in sorted(set(st)):
        s = sum(V/y for y in st if y >= V)
        worst = max(worst, s)
print(f'(c) worst block sum over 3000 random blocks and all levels: {worst:.4f} (bound 49.8265)')
def is_min(w, K=10):
    fw = [w]
    for _ in range(K): fw.append(T(fw[-1]))
    for y in fw:
        fr = [y]
        for _ in range(K):
            nx = []
            for z in fr:
                nx.append(2*z)
                if (2*z-1) % 3 == 0 and (2*z-1)//3 > 0: nx.append((2*z-1)//3)
            fr = nx
            if any(v < w for v in fr): return False
    return True
mins = [w for w in range(10**6, 10**6+30000) if is_min(w)]
bad = [w for w in mins if w % 4 != 3 or w % 3 == 2]
print(f'(d) minima at depth 10 in [1e6, 1e6+30000): {len(mins)}; residue violations: {len(bad)}')
