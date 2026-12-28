"""Read the 87 refined cell certificates out of Collatz/WindowRefined/Cells01..10.lean.
Usage: python3 cells_from_lean.py FOLDER_WITH_THE_LEAN_FILES OUT.json"""
import json, re, sys, glob, os
LEVEL = {"A": 2151, "B": 25505}
pat = re.compile(r"theorem (cell([AB])Refined(\d+)) :\s+shortRefined \(schemeRefined \.([ab])\) level([AB])_refined (\d+) (\d+) (\d+) = (\d+) := by\s+decide \+kernel")
cells, other = [], []
for path in sorted(glob.glob(os.path.join(sys.argv[1], "Cells*.lean"))):
    text = open(path).read()
    names = re.findall(r"^theorem (\S+)", text, flags=re.M)
    found = pat.findall(text)
    for name, R, idx, row, R2, z, w, t, value in found:
        assert R.lower() == row and R == R2
        cells.append([name, row, LEVEL[R], int(z), int(w), int(t), int(value)])
    other += [n for n in names if n not in {f[0] for f in found}]
cells.sort(key=lambda c: (c[1], c[3]))
json.dump(cells, open(sys.argv[2], "w"))
for row, (num, den, n) in {"a": (114208327604, 72057431991, 41), "b": (217976794617, 137528045312, 44)}.items():
    mine = [c for c in cells if c[1] == row]
    cuts = sorted({(-j * num) % den for j in range(n + 1)}) + [den]
    ok = [c[3] for c in mine] == cuts[:-1] and [c[4] for c in mine] == cuts[1:]
    print(f"row {row}: {len(mine)} cells; endpoints are exactly the cut points -j*num mod den, j = 0..{n}: {ok}; targets from {min(c[5] for c in mine)} to {max(c[5] for c in mine)}")
print(len(cells), "refined cells;", len(other), "other theorems in the files (the barrier's certificates):", other[:3], "...")
