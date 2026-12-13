#!/usr/bin/env python3
"""Independent forward-orbit check of the reverse-tree counts.

The main tree builder walks backwards from cycles.  This checker instead walks
forward from every n <= X, finds the cycle basin and the number of shortcut
steps needed to first hit the basin, and compares those counts with the
reverse-tree level counts restricted to nodes <= X.  Exact Python integers.
"""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path

from predecessor_trees import BASINS


def T(x: int, c: int) -> int:
    return (3 * x + c) // 2 if (x & 1) else x // 2


def cycle_maps(c: int):
    basin_of = {}
    period_of = {}
    for cc, bmin, cyc in BASINS:
        if cc != c:
            continue
        period_of[bmin] = len(cyc)
        for x in cyc:
            assert x not in basin_of
            basin_of[x] = bmin
    return basin_of, period_of


def forward_counts(c: int, X: int, cap: int, max_depth: int):
    basin_of, period_of = cycle_maps(c)
    counts = Counter()       # (basin_min, depth) -> count
    unknown = 0
    max_seen = 0
    # Memoize (destination basin, steps-to-cycle) for values already settled.
    memo: dict[int, tuple[int, int] | None] = {}
    for n in range(1, X + 1):
        if n in memo:
            rec = memo[n]
            if rec is None:
                unknown += 1
                continue
            b, dep = rec
            if dep <= max_depth:
                counts[(b, dep)] += 1
            continue
        path = []
        pos = {}
        x = n
        while x not in memo and x not in pos and len(path) < cap:
            if x in basin_of:
                break
            pos[x] = len(path)
            path.append(x)
            x = T(x, c)
            if x > max_seen:
                max_seen = x
        if x in basin_of:
            b = basin_of[x]
            base_depth = 0
            # The cycle node x is hit at the end of path.
            for i, y in enumerate(path):
                memo[y] = (b, len(path) - i)
            rec = (b, len(path))
        elif x in memo:
            rec = memo[x]
            if rec is not None:
                b, dep = rec
                for i, y in enumerate(path):
                    memo[y] = (b, dep + len(path) - i)
                rec = (b, dep + len(path))
            else:
                for y in path:
                    memo[y] = None
                unknown += 1
                continue
        else:
            for y in path:
                memo[y] = None
            unknown += 1
            continue
        if rec[1] <= max_depth:
            counts[(rec[0], rec[1])] += 1
    return counts, unknown, max_seen


def reverse_counts_leq(c: int, cycle: tuple[int, ...], D: int, X: int):
    level = list(cycle)
    visited = set(level)
    out = {0: sum(1 for x in level if x <= X)}
    for d in range(1, D + 1):
        nxt = []
        for x in level:
            ys = [2 * x]
            q = 2 * x - c
            if q > 0 and q % 3 == 0:
                ys.append(q // 3)
            for y in ys:
                if y not in visited:
                    visited.add(y)
                    nxt.append(y)
        level = nxt
        out[d] = sum(1 for x in level if x <= X)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bound", type=int, default=1_000_000)
    ap.add_argument("--max-depth", type=int, default=20)
    ap.add_argument("--cap", type=int, default=100_000)
    ap.add_argument("--out-dir", type=Path, default=Path("out"))
    args = ap.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    lines = []
    lines.append("Forward-orbit semantic check of predecessor-tree counts")
    lines.append(f"Starts n = 1..{args.bound:,}; compare depths 0..{args.max_depth}; "
                 f"orbit cap {args.cap:,}.")
    lines.append("For each basin and depth, forward_count is the exact number of checked")
    lines.append("starts whose first cycle hit is that basin at that depth; reverse_tree_count")
    lines.append("is the number of reverse-tree nodes at that depth whose value is <= bound.")
    lines.append("They must match exactly.")
    lines.append("")
    all_ok = True
    for c in (1, -1, 5):
        fcounts, unknown, max_seen = forward_counts(c, args.bound, args.cap, args.max_depth)
        lines.append(f"c = {c}: unknown/nonterminating starts = {unknown}; "
                     f"largest value visited = {max_seen}")
        for cc, bmin, cyc in BASINS:
            if cc != c:
                continue
            rcounts = reverse_counts_leq(c, cyc, args.max_depth, args.bound)
            mismatches = []
            total_f = total_r = 0
            for d in range(args.max_depth + 1):
                f = fcounts[(bmin, d)]
                r = rcounts[d]
                total_f += f
                total_r += r
                if f != r:
                    mismatches.append((d, f, r))
            status = "OK" if not mismatches else "MISMATCH"
            if mismatches:
                all_ok = False
            lines.append(f"  min {bmin:4d}, period {len(cyc):2d}: {status}; "
                         f"forward-total through depth {args.max_depth} = {total_f}, "
                         f"reverse-total = {total_r}")
            if mismatches:
                lines.append(f"    mismatches (depth, forward, reverse): {mismatches}")
    lines.append("")
    lines.append("OVERALL: " + ("all checked counts match exactly" if all_ok else "MISMATCHES FOUND"))
    text = "\n".join(lines) + "\n"
    (args.out_dir / "verification.txt").write_text(text)
    print(text, end="")
    if not all_ok:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
