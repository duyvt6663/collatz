"""Reduced-scale independent check of N123: every window of whole gaps (<= 83 actual steps) inside any two
consecutive blocks G_a G_b.  A window is 'faster' if k odd inverse moves from its endpoint fit in one step less.
N123 predicts: faster windows exist exactly when the pair is (6,0)."""
import subprocess
X, Y = '1112222', '11112222222'
G = [X*i + Y + X*(6-i) for i in range(7)]
def endpoint_residue(gw):
    k = len(gw); S = 0; D = 0
    for t in map(int, gw):            # forward affine on odd-to-odd gaps: x -> (3x+1)/2^t
        D = 3*D + (1 << S); S += t
    m = 3**k
    return S, (D * pow(2, -S, m)) % m  # 2^S X = 3^k x + D
windows = {}
for a in range(7):
    for b in range(7):
        g = G[a] + G[b]
        for i in range(len(g)):
            s = 0
            for j in range(i, len(g)):
                s += int(g[j])
                if s > 83: break
                if i < 53 <= j or (i >= 53) or (j < 53):
                    windows.setdefault(g[i:j+1], set()).add((a, b, i < 53 <= j))
words = sorted(windows)
lines = []
for w in words:
    S, r = endpoint_residue(w)
    lines.append(f'{len(w)} {S-1} {r}')
out = subprocess.run(['./n123_route'], input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.split()
res = list(map(int, out[::2])); nodes = list(map(int, out[1::2]))
fast = [w for w, r in zip(words, res) if r]
pairs = set()
for w in fast:
    pairs |= {(a, b) for a, b, cross in windows[w] if cross}
only_inside = [w for w in fast if not any(cross for a, b, cross in windows[w])]
print('distinct windows', len(words), '; faster windows', len(fast), '; DFS nodes max', max(nodes), 'total', sum(nodes))
print('pairs whose boundary-crossing windows include a faster one:', sorted(pairs))
print('faster windows lying inside one block:', len(only_inside))
u = '2222222111122222221112222111222211122221'
print('N123 word u found faster:', u in fast, '; shortest faster window (gaps, steps):', min((len(w), sum(map(int, w))) for w in fast) if fast else None)
