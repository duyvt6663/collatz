#!/usr/bin/env python3
"""Find shortcut-map cycles reached from positive starts below a fixed bound.

This is a bounded encounter search, not an exhaustive search over all positive
cycles.  It is used to document where the cycle list in predecessor_trees.py
comes from.  All arithmetic is Python integer arithmetic.
"""
import argparse


def T(x: int, c: int) -> int:
    return (3 * x + c) // 2 if (x & 1) else x // 2


def discover(c: int, limit: int, step_cap: int):
    seen = {}                 # start -> a number on its eventual path/cycle
    cycles = {}
    capped = 0
    max_value = 0
    for n in range(1, limit + 1):
        if n in seen:
            continue
        x = n
        path = []
        pos = {}
        while x not in seen and x not in pos and len(path) < step_cap:
            pos[x] = len(path)
            path.append(x)
            if x > max_value:
                max_value = x
            x = T(x, c)
        if x in pos:
            cyc = tuple(path[pos[x]:])
            cycles[min(cyc)] = cyc
        elif len(path) >= step_cap:
            capped += 1
        for y in path:
            seen[y] = x
    return cycles, capped, max_value


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=2_000_000)
    ap.add_argument("--step-cap", type=int, default=100_000)
    args = ap.parse_args()

    print("Bounded cycle-encounter search for T_c(x) = x/2 if x even, (3x+c)/2 if x odd.")
    print(f"Starts searched: 1 <= n <= {args.limit:,}; path cap = {args.step_cap:,} steps.")
    print("This is NOT an exhaustive search over all positive cycles: it lists the")
    print("cycles reached by the searched starts.")
    for c in (1, -1, 5):
        cycles, capped, max_value = discover(c, args.limit, args.step_cap)
        print()
        print(f"c = {c}: {len(cycles)} cycle(s) encountered; path-cap hits = {capped}; "
              f"largest value visited = {max_value}")
        for mn in sorted(cycles):
            cyc = cycles[mn]
            assert mn == min(cyc)
            print(f"  period {len(cyc):2d}, min {mn:4d}, members {list(cyc)}")
            for i, x in enumerate(cyc):
                assert T(x, c) == cyc[(i + 1) % len(cyc)]


if __name__ == "__main__":
    main()
