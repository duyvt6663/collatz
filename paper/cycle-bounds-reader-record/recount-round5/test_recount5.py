"""Tests of recount5.py: (1) the forward count against a literal transcription of Lean's walkSeed on short tails;
(2) one full cell against the kernel's value, with timing."""
import json, random, sys, time
from recount5 import Cell, CUT, TIP
cells = json.load(open(sys.argv[1]))
rnd = random.Random(20261226)
checked = 0
for name, row, level, z, w, t, stated in rnd.sample(cells, 6):
    for _ in range(6):
        k = rnd.choice([1, 2, 3, 4, 5])
        b = rnd.choice([1, 300, 900, 2500, t + TIP])
        cell = Cell(row, level * 2 ** 60, z, w, b - TIP if b > TIP else 0)
        cell.b = b
        h, m = rnd.randrange(0, 12), rnd.random() < 0.4
        for seed in (cell.cap_ceil3, cell.cap_floor3, cell.cap):
            ref = cell.walk_ref(seed, k, h, m, b)
            got = cell.forward({(h, m): 1}, seed, j0=cell.len - k)
            assert ref == got, (name, k, b, h, m, ref, got)
            checked += 1
print(checked, "short tails: the forward count equals the transcription of walkSeed")
name, row, level, z, w, t, stated = cells[int(sys.argv[2]) if len(sys.argv) > 2 else 0]
t0 = time.time(); cell = Cell(row, level * 2 ** 60, z, w, t); value, how = cell.short_refined(); dt = time.time() - t0
print(f"{name}: kernel {stated} | mine {value} | {'equal' if value == stated else 'DIFFERENT'} | {how} | {dt:.1f} s | f = {cell.f}, width = {cell.width}, b = {cell.b}")
