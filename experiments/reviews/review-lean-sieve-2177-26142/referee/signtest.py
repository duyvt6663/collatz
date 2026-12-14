"""Sign test for the verified-predecessor sieve (WindowSieve.lean, NOTES-round3).
Checks the plus identities, their 3n-1 mirror analogues, and what the mirror sieve
would need on the mirror's own cycles.  Exact integers; runs in seconds."""
import random
from decimal import Decimal as Dm, getcontext
getcontext().prec = 50

def T(n):  return n // 2 if n % 2 == 0 else 3 * n + 1      # ordinary 3n+1 map
def Tm(n): return n // 2 if n % 2 == 0 else 3 * n - 1      # ordinary 3n-1 map
def it(f, n, k):
    for _ in range(k): n = f(n)
    return n

random.seed(1)
xs = list(range(1, 2_000_001, 2)) + [random.randrange(2**70, 2**73) | 1 for _ in range(200_000)]
bad = {"plus_transport": 0, "plus_merge": 0, "plus_mark_to_quarter": 0,
       "mirror_transport_ceil": 0, "mirror_merge_ceil": 0}
tested = dict.fromkeys(bad, 0)
plus_rule_on_mirror = [0, 0]   # [cases, failures] of the floor identity applied to 3n-1
for x in xs:
    # plus: exponent one <=> x = 3 mod 4; y = (3x+1)/2 odd
    if x % 4 == 3:
        y = (3 * x + 1) // 2; assert y % 2 == 1
        tested["plus_transport"] += 1
        bad["plus_transport"] += it(T, x // 2, 2) != y // 2
    # plus: exponent >= 3 <=> x = 5 mod 8
    if (3 * x + 1) % 8 == 0:
        assert x % 8 == 5
        tested["plus_merge"] += 1
        bad["plus_merge"] += it(T, x, 3) != T(x // 4)
        tested["plus_mark_to_quarter"] += 1
        bad["plus_mark_to_quarter"] += T(x // 2) != x // 4
    # mirror: exponent one <=> x = 1 mod 4 ; y = (3x-1)/2 odd
    if (3 * x - 1) % 4 == 2:
        y = (3 * x - 1) // 2; assert y % 2 == 1 and x % 4 == 1
        tested["mirror_transport_ceil"] += 1
        bad["mirror_transport_ceil"] += it(Tm, (x + 1) // 2, 2) != (y + 1) // 2
        plus_rule_on_mirror[0] += 1
        plus_rule_on_mirror[1] += it(Tm, x // 2, 2) != y // 2
    if (3 * x - 1) % 8 == 0:
        assert x % 8 == 3
        tested["mirror_merge_ceil"] += 1
        bad["mirror_merge_ceil"] += it(Tm, x, 3) != Tm((x + 1) // 4)
print("identity failures / cases:", {k: f"{bad[k]}/{tested[k]}" for k in bad})
print("plus floor-transport applied to 3n-1: failures", plus_rule_on_mirror[1], "of", plus_rule_on_mirror[0])

# mirror cycles and the mirror sieve
def cycle_of(n, f):
    seen = []
    while n not in seen:
        seen.append(n); n = f(n)
    c = seen[seen.index(n):]
    return c
cycles = {}
for n in range(1, 200):
    c = cycle_of(n, Tm); key = min(c)
    cycles.setdefault(key, c)
LN2 = Dm(2).ln(); LN3 = Dm(3).ln()
for key, c in sorted(cycles.items()):
    odd = [x for x in c if x % 2]
    L = len(c) - len([x for x in c if x % 2 == 0]) * 0  # ordinary steps
    K = len(odd); Ls = len([x for x in c if x % 2 == 0])  # shortcut length = number of halvings
    print(f"mirror cycle min {key}: odd {sorted(odd)}, (K, shortcut L) = ({K}, {Ls}), "
          f"L ln2 - K ln3 = {float(Ls*LN2 - K*LN3):+.4f}")
def fate(n):
    c = cycle_of(n, Tm); return min(c)
for key in (5, 17):
    c = cycles[key]
    for x in sorted(x for x in c if x % 2):
        y = 3 * x - 1; a = 0
        while y % 2 == 0: y //= 2; a += 1
        note = ""
        if a >= 3: note = f"  a>=3: merges with (x+1)/4 = {(x+1)//4}, whose orbit ends in the cycle with min {fate((x+1)//4)}"
        if a == 1: note = f"  a=1: would pass a mark if (x+1)/2 = {(x+1)//2} reached 1; its orbit ends in cycle min {fate((x+1)//2)}"
        print(f"  x={x} exponent {a}{note}")
print("smallest n>1 not reaching 1 under 3n-1:", next(n for n in range(2, 100) if fate(n) != 1))
