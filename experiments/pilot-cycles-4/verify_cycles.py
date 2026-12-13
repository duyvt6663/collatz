#!/usr/bin/env python3
"""Validate and independently re-search the pilot-cycles-4 results.

Two checks are performed:

1. Every cycle listed in out/cycles_full.csv is checked directly against the
   map, and independently rebuilt from its smallest element.
2. The whole exhaustive search is repeated with a different bookkeeping
   scheme: a ``fate`` map stores the eventual cycle minimum for every value
   visited so far, and each new path records its own positions locally.

The second search must produce exactly the same cycle minima for every k.
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
DEFAULT_LIMIT = 1_000_000
DEFAULT_MAX_STEPS_PER_PATH = 10_000_000


def shortcut(n: int, k: int) -> int:
    if n & 1:
        return (3 * n + k) // 2
    return n // 2


def allowed_ks(k_max: int = 99) -> list[int]:
    return [k for k in range(1, k_max + 1, 2) if k % 3 != 0]


def rebuild_cycle(minimum: int, k: int, max_steps: int) -> list[int]:
    """Follow T_k from its minimum until it returns; return the cycle."""
    cycle: list[int] = []
    n = minimum
    for _ in range(max_steps):
        cycle.append(n)
        n = shortcut(n, k)
        if n == minimum:
            return cycle
    raise AssertionError(
        f"cycle starting at {minimum} for k={k} did not close within {max_steps} steps"
    )


def independent_search(k: int, limit: int, max_steps: int) -> set[int]:
    """Re-search cycles using a fate map and per-path local positions."""
    fate: dict[int, int] = {}
    cycle_minima: set[int] = set()
    for start in range(1, limit):
        if start in fate:
            continue
        path: list[int] = []
        pos: dict[int, int] = {}
        n = start
        while n not in fate and n not in pos:
            pos[n] = len(path)
            path.append(n)
            if len(path) > max_steps:
                raise RuntimeError(
                    f"step cap exceeded in verification search: k={k}, start={start}"
                )
            n = shortcut(n, k)
        if n in pos:
            cycle = path[pos[n]:]
            minimum = min(cycle)
            cycle_minima.add(minimum)
        else:
            minimum = fate[n]
        for x in path:
            fate[x] = minimum
    return cycle_minima


def read_rows(path: Path) -> list[dict[str, str]]:
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--limit", type=int, default=DEFAULT_LIMIT)
    ap.add_argument("--k-max", type=int, default=99)
    ap.add_argument("--max-steps-per-path", type=int, default=DEFAULT_MAX_STEPS_PER_PATH)
    ap.add_argument("--out-dir", type=Path, default=HERE / "out")
    args = ap.parse_args(argv)

    out_dir = args.out_dir
    cycle_rows = read_rows(out_dir / "cycles_full.csv")
    summary_rows = read_rows(out_dir / "summary_by_k.csv")
    metadata = json.loads((out_dir / "results.json").read_text())
    ks = allowed_ks(args.k_max)

    print("PILOT-CYCLES-4 verification", flush=True)
    print(f"limit_exclusive={args.limit}", flush=True)
    print(f"k_values={','.join(str(k) for k in ks)}", flush=True)
    print(f"cycle_rows={len(cycle_rows)}", flush=True)

    by_k: dict[int, list[dict[str, Any]]] = {k: [] for k in ks}
    for row in cycle_rows:
        k = int(row["k"])
        vals = [int(x) for x in row["cycle"].split()]
        minimum = int(row["min_element"])
        period = int(row["period"])
        maximum = int(row["max_element"])
        odd_steps = int(row["odd_steps"])
        even_steps = int(row["even_steps"])

        if k not in by_k:
            raise AssertionError(f"unexpected k={k} in cycles_full.csv")
        if vals[0] != minimum:
            raise AssertionError(f"k={k}: first cycle value is not the minimum")
        if min(vals) != minimum:
            raise AssertionError(f"k={k}: reported minimum is not the true minimum")
        if len(vals) != period:
            raise AssertionError(f"k={k}: period mismatch")
        if max(vals) != maximum:
            raise AssertionError(f"k={k}: max_element mismatch")
        if sum(1 for x in vals if x & 1) != odd_steps:
            raise AssertionError(f"k={k}: odd_steps mismatch")
        if sum(1 for x in vals if not (x & 1)) != even_steps:
            raise AssertionError(f"k={k}: even_steps mismatch")
        if len(set(vals)) != len(vals):
            raise AssertionError(f"k={k}: cycle contains a repeated value")

        for i, x in enumerate(vals):
            if shortcut(x, k) != vals[(i + 1) % len(vals)]:
                raise AssertionError(f"k={k}: stored cycle does not close at index {i}")

        rebuilt = rebuild_cycle(minimum, k, args.max_steps_per_path)
        if rebuilt != vals:
            # The stored cycle should match the rebuilt sequence exactly.
            raise AssertionError(
                f"k={k}, min={minimum}: rebuilt cycle differs from stored cycle"
            )
        by_k[k].append(
            {
                "min_element": minimum,
                "period": period,
                "max_element": maximum,
                "odd_steps": odd_steps,
                "even_steps": even_steps,
            }
        )

    summary_by_k: dict[int, dict[str, Any]] = {}
    for row in summary_rows:
        k = int(row["k"])
        summary_by_k[k] = {
            "num_cycles": int(row["num_cycles"]),
            "cycle_minima": [int(x) for x in row["cycle_minima"].split(";") if x != ""],
            "periods": [int(x) for x in row["periods"].split(";") if x != ""],
            "max_elements": [int(x) for x in row["max_elements"].split(";") if x != ""],
        }

    if set(summary_by_k) != set(ks):
        raise AssertionError("summary_by_k.csv does not contain exactly the requested k values")

    total_cycles = 0
    for k in ks:
        rows = by_k[k]
        minima = [r["min_element"] for r in rows]
        summary = summary_by_k[k]
        if len(rows) != summary["num_cycles"]:
            raise AssertionError(f"k={k}: row count differs from summary")
        if minima != summary["cycle_minima"]:
            raise AssertionError(f"k={k}: minima differ from summary")
        if [r["period"] for r in rows] != summary["periods"]:
            raise AssertionError(f"k={k}: periods differ from summary")
        if [r["max_element"] for r in rows] != summary["max_elements"]:
            raise AssertionError(f"k={k}: max elements differ from summary")
        if len(minima) != len(set(minima)):
            raise AssertionError(f"k={k}: duplicate cycle minimum")
        if k not in minima:
            raise AssertionError(
                f"k={k}: expected trivial cycle (k, 2k) with minimum k was not found"
            )
        total_cycles += len(rows)

    if total_cycles != int(metadata["total_cycles"]):
        raise AssertionError("total_cycles differs from results.json")
    if total_cycles != len(cycle_rows):
        raise AssertionError("total_cycles differs from cycles_full.csv row count")

    print(f"cycle_validation=OK total_cycles={total_cycles}", flush=True)

    # Independent exhaustive re-search.  This is the long part.
    t_all = time.perf_counter()
    for k in ks:
        t0 = time.perf_counter()
        independent = independent_search(k, args.limit, args.max_steps_per_path)
        reported = set(summary_by_k[k]["cycle_minima"])
        if independent != reported:
            missing = sorted(reported - independent)
            extra = sorted(independent - reported)
            raise AssertionError(
                f"independent search mismatch for k={k}: missing={missing} extra={extra}"
            )
        print(
            f"k={k:2d} independent_recheck=OK num_cycles={len(independent)} "
            f"minima={sorted(independent)} sec={time.perf_counter()-t0:.3f}",
            flush=True,
        )

    print(
        f"INDEPENDENT_RECHECK=OK k={len(ks)} total_cycles={total_cycles} "
        f"seconds={time.perf_counter()-t_all:.3f}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
