"""Check W52's sentence 'The opening rule alone accounts for 8,467 of those [8,567]':
is every live word counted in compress.py's 'initial' column also in its 'rejected' set?
Imports W53's verbatim compress.layers (run from this directory)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'verbatim'))
from compress import layers, dominators
rejected = set()
for n, words in layers(21):
    rejected = {r + b for r in rejected for b in (0, 1 << (n - 1))}
    new = {w.r for w, v in dominators(n, words)}
    live = {w.r for w, v in words}
    rejected = (rejected & live) | new
    init = set()
    for r in live:
        q = r + 1; k = (q & -q).bit_length() - 1
        if k >= 3 and k + 2 <= n and (3 ** k * (q >> k) - 1) % 4 == 0: init.add(r)
    print(n, len(init), len(init & rejected), 'subset' if init <= rejected else 'NOT SUBSET', 'new==rejected' if new == rejected else 'new!=rejected')
