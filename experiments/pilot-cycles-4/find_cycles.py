#!/usr/bin/env python3
"""Exhaustive cycle search for the shortcut maps T_k.

For odd k not divisible by 3, T_k is the shortcut map

    T_k(n) = n/2             if n is even
    T_k(n) = (3*n + k)/2     if n is odd.

This script scans every starting value 1 <= n < limit.  It uses a global
memo of already-visited values so that each value reached by the scan is
processed at most once once.  For a new start it follows T_k and records a
cycle exactly when the path first revisits a value from the same path.

Usage (from this directory):
    python3 find_cycles.py

The default run is the pilot task: limit=1_000_000, odd k from 1 to 99 not
divisible by 3.  Outputs are written to out/.
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
import time
from pathlib import Path
from typing import Any

DEFAULT_LIMIT = 1_000_000
DEFAULT_K_MAX = 99
DEFAULT_MAX_STEPS_PER_PATH = 10_000_000


def shortcut(n: int, k: int) -> int:
    """One step of the shortcut 3n+k map."""
    if n & 1:
        return (3 * n + k) // 2
    return n // 2


def allowed_ks(k_max: int) -> list[int]:
    """Odd k in [1, k_max] that are not divisible by 3."""
    return [k for k in range(1, k_max + 1, 2) if k % 3 != 0]


def validate_cycle(cycle: list[int], k: int) -> None:
    """Raise if the listed values do not form one closed T_k orbit."""
    if not cycle:
        raise AssertionError("empty cycle")
    if len(set(cycle)) != len(cycle):
        raise AssertionError(f"repeated value inside cycle for k={k}: {cycle}")
    if cycle[0] != min(cycle):
        raise AssertionError(f"cycle is not rotated to its minimum for k={k}")
    for i, n in enumerate(cycle):
        nxt = shortcut(n, k)
        want = cycle[(i + 1) % len(cycle)]
        if nxt != want:
            raise AssertionError(
                f"cycle fails T_{k}({n})={want}: got {nxt}; cycle={cycle}"
            )


def search_k(k: int, limit: int, max_steps_per_path: int) -> dict[str, Any]:
    """Search all starts 1 <= start < limit for cycles of T_k.

    ``seen`` maps a value to the id of the first path that reached it.  If a
    path reaches a value from an older path, it has joined an orbit whose
    cycle (if any) was already found.  If it reaches a value from its own
    path, the suffix from that first occurrence is a cycle.  Since paths are
    processed one at a time, this is exact up to the safety step cap.
    """
    seen: dict[int, int] = {}
    run_id = 0
    starts_skipped = 0
    paths_followed = 0
    states_visited = 0
    max_path_nodes = 0
    max_value_seen = 0
    cycles: list[dict[str, Any]] = []

    t0 = time.perf_counter()
    for start in range(1, limit):
        if start in seen:
            starts_skipped += 1
            continue

        run_id += 1
        paths_followed += 1
        path: list[int] = []
        n = start
        local_nodes = 0

        while True:
            old_run = seen.get(n)
            if old_run is not None:
                if old_run == run_id:
                    first = path.index(n)
                    cycle = path[first:]
                    minimum = min(cycle)
                    first_min = cycle.index(minimum)
                    cycle = cycle[first_min:] + cycle[:first_min]
                    validate_cycle(cycle, k)
                    cycles.append(
                        {
                            "k": k,
                            "min_element": minimum,
                            "period": len(cycle),
                            "max_element": max(cycle),
                            "odd_steps": sum(1 for x in cycle if x & 1),
                            "even_steps": sum(1 for x in cycle if not (x & 1)),
                            "cycle": cycle,
                        }
                    )
                break

            seen[n] = run_id
            path.append(n)
            states_visited += 1
            local_nodes += 1
            if n > max_value_seen:
                max_value_seen = n
            if local_nodes > max_steps_per_path:
                raise RuntimeError(
                    f"step cap {max_steps_per_path} exceeded for k={k}, "
                    f"start={start}; result is incomplete"
                )
            n = shortcut(n, k)

        if local_nodes > max_path_nodes:
            max_path_nodes = local_nodes

    cycles.sort(key=lambda c: c["min_element"])
    minima = [c["min_element"] for c in cycles]
    if len(minima) != len(set(minima)):
        raise AssertionError(f"duplicate cycle minimum for k={k}")

    elapsed = time.perf_counter() - t0
    return {
        "k": k,
        "limit_exclusive": limit,
        "num_cycles": len(cycles),
        "cycle_minima": minima,
        "cycles": cycles,
        "starts_scanned": limit - 1,
        "starts_skipped_already_seen": starts_skipped,
        "paths_followed": paths_followed,
        "states_visited": states_visited,
        "max_path_nodes": max_path_nodes,
        "max_value_seen": max_value_seen,
        "unresolved_paths": 0,
        "elapsed_seconds": elapsed,
    }


def write_outputs(results: list[dict[str, Any]], out_dir: Path, metadata: dict[str, Any]) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)

    with (out_dir / "cycles_full.csv").open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "k",
                "cycle_index",
                "min_element",
                "period",
                "max_element",
                "odd_steps",
                "even_steps",
                "cycle",
            ]
        )
        for res in results:
            for i, c in enumerate(res["cycles"], start=1):
                w.writerow(
                    [
                        c["k"],
                        i,
                        c["min_element"],
                        c["period"],
                        c["max_element"],
                        c["odd_steps"],
                        c["even_steps"],
                        " ".join(str(x) for x in c["cycle"]),
                    ]
                )

    with (out_dir / "cycles.csv").open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "k",
                "cycle_index",
                "min_element",
                "period",
                "max_element",
                "odd_steps",
                "even_steps",
            ]
        )
        for res in results:
            for i, c in enumerate(res["cycles"], start=1):
                w.writerow(
                    [
                        c["k"],
                        i,
                        c["min_element"],
                        c["period"],
                        c["max_element"],
                        c["odd_steps"],
                        c["even_steps"],
                    ]
                )

    with (out_dir / "summary_by_k.csv").open("w", newline="") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "k",
                "num_cycles",
                "cycle_minima",
                "periods",
                "max_elements",
                "states_visited",
                "max_path_nodes",
                "max_value_seen",
                "elapsed_seconds",
            ]
        )
        for res in results:
            w.writerow(
                [
                    res["k"],
                    res["num_cycles"],
                    ";".join(str(x) for x in res["cycle_minima"]),
                    ";".join(str(c["period"]) for c in res["cycles"]),
                    ";".join(str(c["max_element"]) for c in res["cycles"]),
                    res["states_visited"],
                    res["max_path_nodes"],
                    res["max_value_seen"],
                    f"{res['elapsed_seconds']:.6f}",
                ]
            )

    payload = dict(metadata)
    payload["results"] = results
    with (out_dir / "results.json").open("w") as f:
        json.dump(payload, f, indent=2)
        f.write("\n")


def main(argv: list[str] | None = None) -> int:
    here = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--limit", type=int, default=DEFAULT_LIMIT,
                    help="exclusive upper bound on starting values (default: 1000000)")
    ap.add_argument("--k-max", type=int, default=DEFAULT_K_MAX,
                    help="largest odd k to test (inclusive; default: 99)")
    ap.add_argument("--max-steps-per-path", type=int,
                    default=DEFAULT_MAX_STEPS_PER_PATH,
                    help="safety cap on new nodes in one path")
    ap.add_argument("--out-dir", type=Path, default=here / "out")
    args = ap.parse_args(argv)

    if args.limit < 2:
        ap.error("--limit must be at least 2")
    ks = allowed_ks(args.k_max)
    if not ks:
        ap.error("no admissible k values")

    started = time.time()
    print("PILOT-CYCLES-4 shortcut-map cycle search", flush=True)
    print(f"limit_exclusive={args.limit}", flush=True)
    print(f"k_values={','.join(str(k) for k in ks)}", flush=True)
    print(f"num_k_values={len(ks)}", flush=True)
    print(f"max_steps_per_path={args.max_steps_per_path}", flush=True)
    print("", flush=True)

    results: list[dict[str, Any]] = []
    for k in ks:
        res = search_k(k, args.limit, args.max_steps_per_path)
        results.append(res)
        print(
            "k={k:2d} num_cycles={n:3d} minima={m} states={s} "
            "paths={p} max_path={mp} max_value={mv} sec={sec:.3f}".format(
                k=k,
                n=res["num_cycles"],
                m=res["cycle_minima"],
                s=res["states_visited"],
                p=res["paths_followed"],
                mp=res["max_path_nodes"],
                mv=res["max_value_seen"],
                sec=res["elapsed_seconds"],
            ),
            flush=True,
        )

    elapsed = time.time() - started
    total_cycles = sum(r["num_cycles"] for r in results)
    total_states = sum(r["states_visited"] for r in results)
    metadata = {
        "task": "pilot-cycles-4",
        "map": "T_k(n)=n/2 if n even; (3n+k)/2 if n odd",
        "limit_exclusive": args.limit,
        "k_values": ks,
        "num_k_values": len(ks),
        "max_steps_per_path": args.max_steps_per_path,
        "total_cycles": total_cycles,
        "total_states_visited": total_states,
        "total_elapsed_seconds": elapsed,
    }
    write_outputs(results, args.out_dir, metadata)

    print("", flush=True)
    print(f"TOTAL k={len(ks)} cycles={total_cycles} states={total_states} seconds={elapsed:.3f}", flush=True)
    print(f"wrote {args.out_dir / 'summary_by_k.csv'}", flush=True)
    print(f"wrote {args.out_dir / 'cycles.csv'}", flush=True)
    print(f"wrote {args.out_dir / 'cycles_full.csv'}", flush=True)
    print(f"wrote {args.out_dir / 'results.json'}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
