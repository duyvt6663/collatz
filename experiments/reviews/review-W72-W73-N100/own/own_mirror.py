"""Sign test: the block coordinates of 3x+1 and 3x-1 obey the same recurrence 8v'=9v-e used in W72/W73.
Shortcut map T(x) = (3x+s)/2 for odd x, x/2 for even x (s=+1 Collatz, s=-1 mirror).
Triples of parities: 110 and 101 (W57). Collatz: v=(x+7)/2 (W57's u=(x+5)/2, v=u+1). Mirror: v=(x-5)/2 (growth audit)."""
def T(x, s): return (3*x+s)//2 if x % 2 else x//2
def triple(x, s):
    p = []; y = x
    for _ in range(3): p.append(y % 2); y = T(y, s)
    return tuple(p), y
out = []
for s, name, v_of in ((+1, 'collatz', lambda x: (x+7)//2), (-1, 'mirror', lambda x: (x-5)//2)):
    ok = tot = 0; code = {}
    for x in range(-2001, 20001, 2):
        p, y = triple(x, s)
        if p not in ((1,1,0), (1,0,1)) or y % 2 == 0: continue   # a triple with an odd endpoint
        v, w = v_of(x), v_of(y)
        e = 9*v - 8*w
        tot += 1
        if e in (0, 1) and v % 8 == e: ok += 1; code.setdefault(p, set()).add(e)
    out.append((name, 'triples', tot, 'obey 8v\'=9v-e with e=v mod 8 in {0,1}:', ok, {''.join(map(str,k)): sorted(v) for k, v in code.items()}))
# where the all-e=0 word (residue R=0) and constant e=1 sit
for s, name, v_of in ((+1, 'collatz', lambda x: (x+7)//2), (-1, 'mirror', lambda x: (x-5)//2)):
    for x in range(-20, 21):
        if x % 2 == 0: continue
        p, y = triple(x, s)
        if p in ((1,1,0),(1,0,1)) and y == x:
            out.append((name, 'fixed triple-orbit at x =', x, 'parities', ''.join(map(str,p)), 'v =', v_of(x)))
# the mirror 17-cycle: shortcut parities and the two-ones-per-triple count
x = 17; par = []
while True:
    par.append(x % 2); x = T(x, -1)
    if x == 17: break
out.append(('mirror 17-cycle shortcut parities', ''.join(map(str, par)), 'length', len(par), 'odd', sum(par),
            'in triple family needs 2/3 odd; has', round(sum(par)/len(par), 4)))
for o in out: print(*o)
