"""All gap words in {1,2}^k with no 22, k <= 28: none has a faster k-gap inverse route (W108 theorem, finite check)."""
import subprocess
from w108_sharp_lib import endpoint_residue
def words(k):
    out = [[]]
    for _ in range(k):
        out = [w + [t] for w in out for t in (1, 2) if not (t == 2 and w[-1:] == [2])]
    return out
tot = 0
for k in range(1, 29):
    ws = words(k); tot += len(ws)
    lines = [f'{k} {S-1} {r}' for S, r in (endpoint_residue(w) for w in ws)]
    out = subprocess.run(['./n123_route'], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split()
    assert out[::2].count('1') == 0, k
print('no-22 words of 1..28 gaps:', tot, 'words, faster routes: 0')
