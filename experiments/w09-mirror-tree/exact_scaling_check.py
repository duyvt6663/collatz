#!/usr/bin/env python3
"""Exact check: the 3x+5 basin through 5 is the 3n+1 basin scaled by 5.

For T_c(x) = (3x+c)/2 (x odd), x/2 (x even), the cycle {5,10} of T_5 is
5*{1,2} and the entire reverse tree is exactly 5 times the c=1 reverse tree.
This is an algebraic identity, not a statistical finding.
"""
from __future__ import annotations

from pathlib import Path

D = 40
c1, root1 = 1, (1, 2)
c5, root5 = 5, (5, 10)


def T(x: int, c: int) -> int:
    return (3 * x + c) // 2 if x & 1 else x // 2


def levels(c: int, root: tuple[int, ...], D: int):
    seen = set(root)
    level = list(root)
    out = [set(root)]
    for _ in range(D):
        nxt = []
        for x in level:
            candidates = [2 * x]
            q = 2 * x - c
            if q > 0 and q % 3 == 0:
                candidates.append(q // 3)
            for y in candidates:
                if y not in seen:
                    assert T(y, c) == x
                    seen.add(y)
                    nxt.append(y)
        level = nxt
        out.append(set(level))
    return out


def main() -> None:
    a = levels(c1, root1, D)
    b = levels(c5, root5, D)
    assert all(T(x, c1) in a[0] for x in root1)
    for d in range(D + 1):
        scaled = {5 * x for x in a[d]}
        assert scaled == b[d], (d, len(scaled), len(b[d]))
        for x in a[d]:
            assert T(5 * x, c5) == 5 * T(x, c1)
    text = (
        "Exact scaling check\n"
        "T_5(5x) = 5*T_1(x) for every positive integer x checked along both\n"
        f"reverse trees.  For every depth d = 0..{D}, the c=5 tree rooted at\n"
        "{5,10} equals 5 times the c=1 tree rooted at {1,2}, as sets.\n"
        f"Checked levels: {D + 1}; each level size: " +
        ", ".join(str(len(a[d])) for d in (1, 5, 10, 20, 30, 40)) +
        " (depths 1,5,10,20,30,40).\n"
        "RESULT: exact identity holds at every checked depth.\n"
    )
    Path("out/exact_scaling_check.txt").write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
