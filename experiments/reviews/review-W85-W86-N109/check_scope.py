"""Referee: scope and sign checks.
(1) 3x-1 mirror: for every x <= 20000 and n <= 300, 3^a < 2^n implies T'^n(x) < x (it is automatic: T'^n(x) = 3^a x/2^n - c, c >= 0).
(2) Collatz on converging starts: the W85 implication fails for some x, so 'nonconverging' is essential."""
def run(x, n_max, sign):
    u, a, out = x, 0, []
    for n in range(1, n_max + 1):
        if u % 2: u = (3*u + sign)//2; a += 1
        else: u //= 2
        out.append((n, a, u))
    return out
bad_mirror = 0
for x in range(1, 20001):
    for n, a, u in run(x, 300, -1):
        if 3**a < 2**n and u >= x: bad_mirror += 1
print("mirror 3x-1: violations of 3^a<2^n => T^n(x)<x for x<=20000, n<=300:", bad_mirror)
ex = []
for x in range(1, 200001):
    for n, a, u in run(x, 400, +1):
        if 3**a < 2**n and u >= x:
            ex.append((x, n, a, u)); break
print("Collatz converging starts x<=200000 with some n<=400, 3^a<2^n and T^n(x)>=x:", len(ex))
print("smallest:", ex[:6])
big = [e for e in ex if e[3] > 4]
print("examples whose endpoint is not in the 1-2 cycle (first 5):", big[:5])
