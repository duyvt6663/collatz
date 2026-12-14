import sys, subprocess
from collections import Counter
sys.path.insert(0, '../author/w111')
import triples           # author's functions, imported unchanged, run at reduced depth
for d in (5, 6, 7):
    ref = Counter(triples.affine(d).values())
    out = subprocess.run(['./w111_brute', str(d)], capture_output=True, text=True).stdout.split()
    brute = {int(a): int(b) for a, b in zip(out[::2], out[1::2])}
    print('depth', d, 'author affine():', sorted(ref.items()), ' brute force:', sorted(brute.items()), ' equal:', dict(ref) == brute)
# the published witness, by plain iteration
x = 33126589661139282692263; word = ''; n = 0
while True:
    w = ''
    for _ in range(4):
        w += str(x & 1); x = (3*x + 1)//2 if x & 1 else x//2
    if w not in ('1110', '1101') or x % 2 == 0: break
    word += 'U' if w == '1110' else 'V'; n += 1
    if n == 25: end = x
print('witness: triples', n, word, 'state after 100 steps', end, 'next 4 bits', w)
