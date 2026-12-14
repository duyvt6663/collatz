"""Independent check of W108's sharpness claim: among all gap words in {1,2}^k with no 222, the first k at which some
word has a faster k-gap inverse route from its endpoint is 21, and then for exactly one word."""
import subprocess
def endpoint_residue(gw):
    k = len(gw); S = 0; D = 0
    for t in gw:
        D = 3*D + (1 << S); S += t
    m = 3**k
    return S, (D * pow(2, -S, m)) % m
def words(k):
    out = [[]]
    for _ in range(k):
        out = [w + [t] for w in out for t in (1, 2) if not (t == 2 and w[-2:] == [2, 2])]
    return out
for k in range(1, 22):
    ws = words(k)
    lines = []
    for w in ws:
        S, r = endpoint_residue(w); lines.append(f'{k} {S-1} {r}')
    out = subprocess.run(['./n123_route'], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split()
    fast = [''.join(map(str, w)) for w, r in zip(ws, out[::2]) if r == '1']
    if fast or k in (10, 15, 20):
        print(k, 'words', len(ws), 'faster', len(fast), fast[:3])
    if fast: break
