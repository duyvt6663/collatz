#!/usr/bin/env python3
"""Sweep the CNF cycle encoding over (c, b, L, K) and write CSV + JSON.

For every feasible (2^L > 3^K and K>=1) instance, enumerate_cycles either
proves UNSAT or enumerates all distinct exact-period cycles up to a model cap.
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Sequence

from sat_cycles import DEFAULT_SOLVER, EncType, enumerate_cycles


FIELDS = [
    "c", "b", "L", "K", "status", "n_vars", "n_clauses",
    "build_s", "solve_s", "total_s", "solver", "models_seen",
    "n_cycles", "cycles_json", "note",
]


def feasible_K(L: int) -> List[int]:
    """K>=1 with 2^L > 3^K, i.e. a positive cycle is arithmetically possible."""
    out = []
    K = 1
    while K <= L and (1 << L) > 3 ** K:
        out.append(K)
        K += 1
    return out


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--c", type=int, choices=(1, 5), nargs="+", default=[1, 5])
    p.add_argument("--b-values", type=int, nargs="+", default=[24])
    p.add_argument("--Lmax", type=int, default=30)
    p.add_argument("--solver", default=DEFAULT_SOLVER)
    p.add_argument("--max-cycles", type=int, default=1000)
    p.add_argument("--out-csv", required=True)
    p.add_argument("--out-json", required=True)
    p.add_argument("--log", default=None)
    args = p.parse_args(argv)

    out_csv = Path(args.out_csv)
    out_json = Path(args.out_json)
    rows: List[Dict[str, Any]] = []
    total_t0 = time.perf_counter()
    stamp = datetime.now(timezone.utc).isoformat()

    with out_csv.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS)
        writer.writeheader()
        for c in args.c:
            for b in args.b_values:
                for L in range(1, args.Lmax + 1):
                    for K in feasible_K(L):
                        t0 = time.perf_counter()
                        res = enumerate_cycles(
                            c, b, L, K,
                            solver_name=args.solver,
                            card_encoding=EncType.seqcounter,
                            max_new_cycles=args.max_cycles,
                        )
                        row = {
                            "c": c, "b": b, "L": L, "K": K,
                            "status": res["status"],
                            "n_vars": res["n_vars"],
                            "n_clauses": res["n_clauses"],
                            "build_s": f"{res['build_s']:.9f}",
                            "solve_s": f"{res['solve_s']:.9f}",
                            "total_s": f"{res['total_s']:.9f}",
                            "solver": res["solver"],
                            "models_seen": res["models_seen"],
                            "n_cycles": len(res["cycles"]),
                            "cycles_json": json.dumps(res["cycles"], separators=(",", ":")),
                            "note": res["note"],
                        }
                        writer.writerow(row)
                        f.flush()
                        rows.append(row)
                        msg = (f"c={c} b={b} L={L} K={K} {res['status']} "
                               f"vars={res['n_vars']} clauses={res['n_clauses']} "
                               f"cycles={len(res['cycles'])} total={res['total_s']:.6f}s")
                        if args.log:
                            print(msg, flush=True)
                        else:
                            print(msg, flush=True)
    total_s = time.perf_counter() - total_t0
    summary = {
        "created_utc": stamp,
        "solver": args.solver,
        "c_values": args.c,
        "b_values": args.b_values,
        "Lmax": args.Lmax,
        "n_instances": len(rows),
        "n_sat": sum(r["status"] == "SAT" for r in rows),
        "n_unsat": sum(r["status"] == "UNSAT" for r in rows),
        "n_skipped_or_other": sum(r["status"] not in ("SAT", "UNSAT") for r in rows),
        "total_wall_s": total_s,
        "cycles": [
            {
                "c": int(r["c"]), "b": int(r["b"]), "L": int(r["L"]),
                "K": int(r["K"]), "cycle": cyc,
            }
            for r in rows
            for cyc in json.loads(r["cycles_json"])
        ],
        "csv": str(out_csv),
    }
    out_json.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(f"wrote {out_csv} and {out_json}; total_wall_s={total_s:.6f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
