#!/usr/bin/env python3
"""Run a bounded (L,K) sweep, each instance in a killable subprocess.

The solver call inside sat_cycles.py cannot be reliably interrupted with a
thread timer, so this wrapper enforces a wall-clock limit by running each
instance as a child process and killing it on timeout.  A timeout is recorded
as status TIMEOUT and is *not* a proof of UNSAT.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "sat_cycles.py"


def feasible_K(L: int) -> List[int]:
    # Product inequality for a nonconstant positive cycle: 2^L > 3^K.
    return [K for K in range(1, L + 1) if (1 << L) > 3 ** K]


def one_instance(c: int, b: int, L: int, K: int, timeout_s: float,
                 solver: str) -> Dict[str, Any]:
    cmd = [
        sys.executable, str(SCRIPT),
        "--c", str(c), "--b", str(b), "--L", str(L), "--K", str(K),
        "--solver", solver, "--enumerate", "--json",
    ]
    t0 = time.perf_counter()
    try:
        cp = subprocess.run(
            cmd, cwd=str(HERE), text=True, capture_output=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return {
            "c": c, "b": b, "L": L, "K": K, "status": "TIMEOUT",
            "n_vars": "", "n_clauses": "", "build_s": "", "solve_s": "",
            "total_s": "", "wall_s": round(time.perf_counter() - t0, 6),
            "n_cycles": "", "cycles_json": "",
            "note": f"killed after wall timeout {timeout_s}s; NOT an UNSAT result",
        }
    wall = time.perf_counter() - t0
    out = (cp.stdout or "").strip()
    try:
        d = json.loads(out.splitlines()[-1])
    except Exception as exc:  # noqa: BLE001
        return {
            "c": c, "b": b, "L": L, "K": K, "status": "ERROR",
            "n_vars": "", "n_clauses": "", "build_s": "", "solve_s": "",
            "total_s": "", "wall_s": round(wall, 6), "n_cycles": "",
            "cycles_json": "",
            "note": f"returncode={cp.returncode}; parse_error={exc}; stderr={cp.stderr[-500:]}",
        }
    d = dict(d)
    d["wall_s"] = round(wall, 6)
    d["n_cycles"] = len(d.get("cycles", []))
    d["cycles_json"] = json.dumps(d.get("cycles", []))
    if cp.returncode != 0:
        d["status"] = "ERROR"
        d["note"] = f"returncode={cp.returncode}; {d.get('note', '')}"
    return d


def main(argv: List[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--c", type=int, nargs="+", choices=(1, 5), required=True)
    p.add_argument("--b", type=int, default=24)
    p.add_argument("--L-start", type=int, default=1)
    p.add_argument("--L-end", type=int, default=30)
    p.add_argument("--timeout", type=float, default=20.0,
                   help="wall-clock seconds per child instance")
    p.add_argument("--jobs", type=int, default=16)
    p.add_argument("--solver", default="cd195")
    p.add_argument("--out-csv", required=True)
    p.add_argument("--out-json", required=True)
    args = p.parse_args(argv)

    tasks: List[Tuple[int, int, int, int]] = []
    for c in args.c:
        for L in range(args.L_start, args.L_end + 1):
            for K in feasible_K(L):
                tasks.append((c, args.b, L, K))
    if not tasks:
        raise SystemExit("no feasible instances in requested range")

    t_all = time.perf_counter()
    rows: List[Dict[str, Any]] = []
    print(f"tasks={len(tasks)} jobs={args.jobs} timeout={args.timeout}s", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = {ex.submit(one_instance, c, b, L, K, args.timeout, args.solver): (c, b, L, K)
                for (c, b, L, K) in tasks}
        for i, fut in enumerate(as_completed(futs), 1):
            row = fut.result()
            rows.append(row)
            print(
                f"[{i}/{len(tasks)}] c={row['c']} b={row['b']} L={row['L']} "
                f"K={row['K']} {row['status']} vars={row['n_vars']} "
                f"clauses={row['n_clauses']} solve={row['solve_s']} "
                f"wall={row['wall_s']} cycles={row['n_cycles']}",
                flush=True,
            )
    rows.sort(key=lambda r: (r["c"], r["L"], r["K"]))

    fields = ["c", "b", "L", "K", "status", "n_vars", "n_clauses",
              "build_s", "solve_s", "total_s", "wall_s", "solver",
              "models_seen", "n_cycles", "cycles_json", "note"]
    with open(args.out_csv, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow(r)
    elapsed = time.perf_counter() - t_all
    counts: Dict[str, int] = {}
    for r in rows:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    summary = {
        "command_argv": sys.argv,
        "b": args.b,
        "c_values": args.c,
        "L_start": args.L_start,
        "L_end": args.L_end,
        "timeout_s_per_instance": args.timeout,
        "jobs": args.jobs,
        "solver": args.solver,
        "n_instances": len(rows),
        "status_counts": counts,
        "elapsed_s": round(elapsed, 6),
        "results": rows,
    }
    with open(args.out_json, "w") as f:
        json.dump(summary, f, indent=2, sort_keys=True)
        f.write("\n")
    print(f"wrote {args.out_csv} and {args.out_json}", flush=True)
    print(f"status_counts={counts} elapsed_s={elapsed:.3f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
