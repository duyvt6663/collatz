"""Audit N2477, item 1: every start below 4096 reaches 1 within 1000 shortcut steps.
Independent brute force.  Reports the true maximum and where it is attained."""
def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def steps_to_one(x, cap=10**6):
    n = 0
    while x != 1:
        x = T(x)
        n += 1
        assert n < cap
    return n

for floor in (2, 16, 256, 4096, 2**14, 2**16, 2**20):
    best = (-1, None)
    for v in range(1, floor):
        s = steps_to_one(v)
        if s > best[0]:
            best = (s, v)
    print(f"floor {floor:8d}: max shortcut steps to reach 1 over 1<=v<floor = {best[0]:4d}, attained first at v={best[1]}")

# ordinary-map count for the same champion below 4096, as a cross-check against the well-known record
def C(x):
    return x // 2 if x % 2 == 0 else 3 * x + 1
best = max(range(1, 4096), key=steps_to_one)
n, y, odd = 0, best, 0
while y != 1:
    odd += y % 2
    y = C(y); n += 1
print(f"champion below 4096: v={best}; ordinary steps={n}, odd steps={odd}, shortcut steps={n-odd}")
assert steps_to_one(best) == n - odd
assert max(steps_to_one(v) for v in range(1, 4096)) <= 1000
print("claim 'within 1000 shortcut steps below 4096': TRUE")
