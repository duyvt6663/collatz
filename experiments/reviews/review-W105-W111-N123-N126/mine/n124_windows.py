"""Independent check of N124's 81-step claim with my own DFS (n123_route): all whole-gap windows of <= 83 steps
starting in the first block of any 5-block concatenation of the four 16-gap blocks."""
import subprocess
from itertools import product
def endpoint_residue(gw):          # same formula as in n123_windows.py
    k = len(gw); S = 0; D = 0
    for t in map(int, gw):
        D = 3*D + (1 << S); S += t
    m = 3**k
    return S, (D * pow(2, -S, m)) % m
S4 = ['1111222212122122', '1111222212221222', '1111222211221222', '1111222212122222']
ws = set()
for bl in product(S4, repeat=5):
    g = ''.join(bl)
    for i in range(16):
        s = 0
        for j in range(i, len(g)):
            s += int(g[j]); ws.add(g[i:j+1])
            if s >= 83: break
ws = sorted(ws)
lines = []
for w in ws:
    S, r = endpoint_residue(w); lines.append(f'{len(w)} {min(82, S-1)} {r}')
out = subprocess.run(['./n123_route'], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split()
print('N124 windows', len(ws), 'faster', sum(map(int, out[::2])))
