"""Small independent checks of W44: block reduction, six-gap equivalence, base-9/8 tree facts,
complexity bound, and the 3x-1 mirror."""
def T(x, s=1): return (3*x+s)//2 if x & 1 else x//2
def blocks(x, s=1, cap=200):
    c = 0
    while c < cap and x & 1:
        bl = ''
        for _ in range(3):
            bl += str(x & 1); x = T(x, s)
        if bl not in ('110', '101') or x % 2 == 0: break
        c += 1
    return c
F = lambda y: -(-9*y // 8)          # ceil(9y/8)
G = lambda y: (9*y) // 8            # floor, the mirror
def run(y, ok=(0, 7), step=F, cap=200):
    c = 0
    while c < cap and y % 8 in ok:
        y = step(y); c += 1
    return c
N = 200000
# 1. reduction: odd-ended A/B block count from x = 2y-5 equals the allowed run of y under ceil(9y/8)
bad = sum(1 for y in range(3, N) if blocks(2*y-5) != run(y))
print('reduction (+1): y in [3,%d): disagreements %d' % (N, bad))
# mirror reduction: y = (x-5)/2, floor(9y/8), allowed residues {0,1}
bad = sum(1 for y in range(-2, N) if blocks(2*y+5, -1) != run(y, (0, 1), G))
print('reduction (-1 mirror, y=(x-5)/2, floor): disagreements %d' % bad)
# 2. gap formula and six-gap equivalence
bad = 0
for y in range(7, N):
    d = (8*F(y) - 9*y)
    assert d == (-y) % 8 and (8*F(y-6) - 9*(y-6)) == (d + 6) % 8
    if F(y) - F(y-6) != (6 if d in (0, 1) else 7): bad += 1
    a, b, g = y, y-6, 0
    while a - b == 6 and g < 200: a, b, g = F(a), F(b), g+1
    if (g - 1 if a - b != 6 else g) != run(y): bad += 1
print('gap table and six-gap persistence = allowed run, y in [7,%d): disagreements %d' % (N, bad))
assert all(F(u+1) - F(u) >= 1 for u in range(1, N))
# 3. base-9/8 tree: unique parent floor(8u/9); children (9u+a)/8, a in 0..8; ordered children
bad = 0
for u in range(0, N):
    ch = [(9*u+a)//8 for a in range(9) if (9*u+a) % 8 == 0]
    if len(ch) != (2 if u % 8 == 0 else 1): bad += 1
    if any(c*8//9 != u for c in ch): bad += 1
    if ch and max(ch) >= min((9*(u+1)+a)//8 for a in range(9) if (9*(u+1)+a) % 8 == 0): bad += 1
print('tree facts for u < %d: failures %d' % (N, bad))
# eight shifted prefixes of an allowed run carry digits d+j in 0..8
y0 = 949573419824799202978569 // 2 + 3   # (x+5)/2 for the third W44 start
y0 = (949573419824799202978569 + 5)//2
ys = [y0]
for _ in range(38): ys.append(F(ys[-1]))
ok = all(0 <= 8*(ys[i+1]-j) - 9*(ys[i]-j) <= 8 for i in range(38) for j in range(8))
print('third start: 38 allowed steps', run(y0) == 38, '; eight shifted prefixes have digits in 0..8:', ok)
# 4. complexity: equal length-m words at i<j force 8^m | y_j - y_i  (checked on the 42-block seed)
y = 37442099401153317788590023; seq = [y]; dig = []
for _ in range(42): dig.append(8*F(seq[-1]) - 9*seq[-1]); seq.append(F(seq[-1]))
viol = 0
for m in range(1, 15):
    for i in range(0, 42-m+1):
        for j in range(i+1, 42-m+1):
            if dig[i:i+m] == dig[j:j+m] and (seq[j]-seq[i]) % 8**m: viol += 1
print('repeated-word divisibility on the 42-step seed: violations', viol)
# 5. mirror: 5 -> 7 -> 10 -> 5 is y=0 (A) / y=1 (B) under floor(9y/8); the pair (1,7) stays six apart
print('mirror fixed points: G(0)=%d G(1)=%d ; runs %d %d' % (G(0), G(1), run(0, (0, 1), G), run(1, (0, 1), G)))
a, b = 7, 1
for _ in range(1000): a, b = G(a), G(b)
print('mirror pair (7,1) after 1000 steps:', (a, b), 'gap', a-b)
print('+1 side: y=0 is x=-5 (cycle -5,-7,-10 of 3x+1 on negatives); F(0)=%d, run %d' % (F(0), run(0)))
# longest allowed runs among growing seeds, both signs
best = max((run(y), y) for y in range(3, 10**6))
bestm = max((run(y, (0, 1), G), y) for y in range(8, 10**6))
print('longest run y<10^6: +1 %s ; mirror (y>=8, growing) %s' % (best, bestm))
