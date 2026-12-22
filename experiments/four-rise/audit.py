"""Cross-check the row counts, all attaining inputs and their actual runs."""

import csv
import re
import sys
from math import comb
from pathlib import Path

GRID = {74: 89, 78: 91, 125: 144, 203: 223, 333: 354, 532: 554, 852: 879}
HERE = Path(__file__).resolve().parent


def runs(x: int) -> tuple[int, ...]:
    """Direct shortcut iteration, separate from the inverse search."""
    out = []
    for i in range(4):
        a = 0
        while x % 2:
            x = (3 * x + 1) // 2
            a += 1
        out.append(a)
        if i == 3:
            break
        d = 0
        while x % 2 == 0:
            x //= 2
            d += 1
        out.append(d)
    return tuple(out)


def main(filename: str) -> None:
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    listed = {n: set() for n in GRID}
    with (HERE / "maxima.tsv").open() as src:
        rows = csv.reader(src, delimiter="\t")
        next(rows)
        for row in rows:
            n, b, x, *counts = map(int, row)
            assert x % 2 and 0 < x < 2**n and x not in listed[n]
            assert GRID[n] == b and runs(x) == tuple(counts)
            assert len(counts) == 7 and min(counts) > 0 and sum(counts[::2]) == b
            listed[n].add(x)

    # Compare with the existing cycle table after reconstructing the runs.
    previous = HERE.parent / "friends/m-cycle-112/rises.txt"
    compared = set()
    for line in previous.read_text().splitlines():
        if line.startswith("4 "):
            _, n, b, *counts = map(int, line.split())
            if n in GRID:
                assert GRID[n] == b and tuple(counts) in {runs(x) for x in listed[n]}
                compared.add(n)
    assert compared == set(GRID)

    output = Path(filename).read_text().splitlines()
    assert [line for line in output if line.startswith("N=")] == (
        HERE / "counts.txt").read_text().splitlines()
    seen = {}
    for line in output:
        if line.startswith("N="):
            t = {k: int(v) for k, v in (item.split("=") for item in line.split())}
            n, b = t["N"], t["max"]
            assert n not in seen and GRID[n] == b
            assert t["entries"] == 1 + comb(b - 1, 2)
            assert t["edge"] == n + comb(n - 1, 2) + comb(n - 1, 3)
            assert t["joins"] == comb(n - 1, 4)
            assert 0 <= t["matches"] <= t["filtered"]
            assert t["replayed"] == t["edge"] + t["matches"]
            assert t["maximizers"] == len(listed[n]) > 0
            seen[n] = set()
        elif (m := re.fullmatch(r"  n=(\d+)", line)):
            x = int(m[1])
            assert x not in seen[n]
            seen[n].add(x)
        elif not re.fullmatch(r"  time=[0-9.e+\-]+s", line):
            raise ValueError(line)
    assert seen == listed
    print(f"Checked all {len(seen)} rows and {sum(map(len, seen.values()))} attaining inputs.")


if __name__ == "__main__":
    main(sys.argv[1])
