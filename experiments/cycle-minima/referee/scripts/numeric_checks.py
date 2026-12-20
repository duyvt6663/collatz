# Three finite facts the Lean proofs decide in the kernel, recomputed independently with Python integers.
import math
def T1(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
x = 36007; k = 0
while x >= 36007 or k == 0:
    x = T1(x); k += 1
print('36007 first drops below itself at shortcut step', k, 'to', x)
worst = (0, 0)
for m in range(2, 36002):
    x = m; k = 0
    while x >= m:
        x = T1(x); k += 1
    if k > worst[1]: worst = (m, k)
print('starts 2..36001: longest wait for a first drop is', worst[1], 'steps, at', worst[0], '(the Lean check allows 135)')
L = 1; bad = []
for n in range(0, 2500):
    if n > 0: L = L * n // math.gcd(L, n)
    if L > 3 ** n: bad.append(n)
print('lcm(1..n) <= 3^n for all n < 2500:', not bad)
