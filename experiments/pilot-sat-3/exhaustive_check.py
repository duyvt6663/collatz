#!/usr/bin/env python3
"""Independent exhaustive cycle search in the finite functional graph n -> T(n).

For a bound N=2^b, only edges with T(n)<N are kept.  A cycle found here is
exactly a cycle all of whose elements lie in [1,N).  This does not parse or use
the SAT encoding; it is a cross-check for small b.
"""
from __future__ import annotations

import argparse
import json
import time
from collections import defaultdict
from typing import Dict, List, Sequence, Tuple


def shortcut_step(n: int, c: int) -> int:
    return (3 * n + c) // 2 if (n & 1) else n // 2


def all_cycles(c: int, b: int) -> List[List[int]]:
    N = 1 << b
    state = bytearray(N)  # 0 unseen, 1 on current path, 2 done
    cycles: Dict[Tuple[int, ...], List[int]] = {}
    for start in range(1, N):
        if state[start]:
            continue
        path: List[int] = []
        pos: Dict[int, int] = {}
        x = start
        while 1 <= x < N and state[x] == 0:
            state[x] = 1
            pos[x] = len(path)
            path.append(x)
            x = shortcut_step(x, c)
        if 1 <= x < N and state[x] == 1:
            cyc = path[pos[x]:]
            i = min(range(len(cyc)), key=lambda k: cyc[k])
            canon = tuple(cyc[i:] + cyc[:i])
            cycles[canon] = list(canon)
        for y in path:
            state[y] = 2
    return sorted(cycles.values(), key=lambda cyc: (len(cyc), min(cyc)))


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--c", type=int, choices=(1, 5), required=True)
    p.add_argument("--b", type=int, required=True)
    p.add_argument("--max-L", type=int, default=1000)
    p.add_argument("--json", action="store_true")
    args = p.parse_args(argv)

    t0 = time.perf_counter()
    all_found = all_cycles(args.c, args.b)
    elapsed = time.perf_counter() - t0
    by_len: Dict[int, List[List[int]]] = defaultdict(list)
    for cyc in all_found:
        if len(cyc) <= args.max_L:
            by_len[len(cyc)].append(cyc)

    rows = []
    for L in sorted(by_len):
        for cyc in by_len[L]:
            rows.append({
                "c": args.c,
                "b": args.b,
                "L": L,
                "K": sum(n & 1 for n in cyc),
                "cycle": cyc,
            })
    out = {
        "c": args.c,
        "b": args.b,
        "bound": 1 << args.b,
        "max_L": args.max_L,
        "n_cycles_with_L_at_most_max": sum(len(v) for v in by_len.values()),
        "n_cycles_total_found": len(all_found),
        "elapsed_s": elapsed,
        "cycles": rows,
    }
    if args.json:
        print(json.dumps(out, sort_keys=True))
    else:
        print(f"c={args.c} b={args.b} bound=2^{args.b}={1<<args.b}")
        print(f"cycles with L <= {args.max_L}: {out['n_cycles_with_L_at_most_max']}")
        for row in rows:
            print(f"L={row['L']:3d} K={row['K']:3d} cycle={row['cycle']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
