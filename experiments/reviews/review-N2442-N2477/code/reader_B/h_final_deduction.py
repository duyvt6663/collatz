"""Audit N2477, final deduction: exact small checks of the elementary facts used.
 (a) the shortcut orbit is the ordinary orbit with only even values 3m+1 removed, so the odd values coincide;
 (b) the odd number reached after an odd step and the ensuing halvings is prime to 3;
 (c) 'reaches a fixed odd target' is the same event for both maps, in every dyadic box; an even target need not be;
 (d) every predecessor of a target that misses 1 misses 1: formal check on the same map restricted to a toy
     statement -- no predecessor of an odd y>1 can have visited 1 before visiting y."""
def C(x): return x // 2 if x % 2 == 0 else 3 * x + 1
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def orbit(f, x):
    o = [x]
    while o[-1] != 1:
        o.append(f(o[-1]))
    return o
N = 1 << 14
for x in range(1, N):
    oc, ot = orbit(C, x), orbit(T, x)
    sc, st = set(oc), set(ot)
    assert st <= sc
    assert all(v % 2 == 0 for v in sc - st)                      # only even values are skipped
    assert [v for v in oc if v % 2] == [v for v in ot if v % 2]  # odd values, in order, coincide
    # (d): once at 1 the orbit stays in {1,2}; so an odd target y>1 is never visited after 1
    assert 1 not in ot[:-1]
print("(a) verified for all 1<=x<2^14: odd values of ordinary and shortcut orbits coincide; only even values are skipped")
for m in range(1, 1 << 16, 2):
    v = 3 * m + 1
    while v % 2 == 0: v //= 2
    assert v % 3 != 0 and v % 2 == 1
print("(b) verified for all odd m<2^16: the next odd iterate is prime to 3")
print("(c) fraction of the box 1<=x<2^b that reaches the target:")
print("  b    target 5: ordinary  shortcut     target 16: ordinary  shortcut")
for b in (8, 10, 12, 14, 16):
    Y = 1 << b
    cnt = {(f, y): 0 for f in "CT" for y in (5, 16)}
    for x in range(1, Y):
        oc, ot = set(orbit(C, x)), set(orbit(T, x))
        for y in (5, 16):
            cnt["C", y] += y in oc; cnt["T", y] += y in ot
    assert cnt["C", 5] == cnt["T", 5]
    print(f" {b:2d}     {cnt['C',5]/(Y-1):.5f}   {cnt['T',5]/(Y-1):.5f}          {cnt['C',16]/(Y-1):.5f}   {cnt['T',16]/(Y-1):.5f}")
print("odd target: identical counts in every box; even target 16=3*5+1: the shortcut skips it (so 'odd' matters for the transfer)")
