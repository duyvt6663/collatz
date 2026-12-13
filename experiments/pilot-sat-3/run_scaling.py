#!/usr/bin/env python3
"""Bit-width scaling for representative cycle instances.

The SAT search is a single-model call (not full cycle enumeration) so that the
same (L,K) can be timed over several b values.  Every SAT model is re-checked
by shortcut_step and parity counting inside solve_instance.
"""
from __future__ import annotations

import argparse
import csv
import json
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, List, Sequence

from sat_cycles import DEFAULT_SOLVER, solve_instance

# (c, L, K, minimum_b_needed_for_the_known_cycle)
TARGETS = [
    (1, 2, 1, 2),
    (5, 2, 1, 4),
    (5, 3, 1, 3),
    (5, 5, 3, 7),
    (5, 27, 17, 13),
]


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--max-b", type=int, default=24)
    p.add_argument("--solver", default=DEFAULT_SOLVER)
    p.add_argument("--out-csv", required=True)
    p.add_argument("--out-json", required=True)
    args = p.parse_args(argv)

    rows: List[dict[str, Any]] = []
    t0 = time.perf_counter()
    for c, L, K, bmin in TARGETS:
        for b in range(bmin, args.max_b + 1):
            res = solve_instance(c, b, L, K, solver_name=args.solver)
            rows.append({
                "c": c, "b": b, "L": L, "K": K,
                "status": res.status,
                "n_vars": res.n_vars,
                "n_clauses": res.n_clauses,
                "build_s": f"{res.build_s:.9f}" if res.build_s is not None else "",
                "solve_s": f"{res.solve_s:.9f}" if res.solve_s is not None else "",
                "total_s": f"{res.total_s:.9f}" if res.total_s is not None else "",
                "solver": res.solver,
                "canonical_cycle": json.dumps(res.canonical_cycle),
                "note": res.note,
            })
            print(f"c={c} L={L} K={K} b={b} {res.status} "
                  f"vars={res.n_vars} clauses={res.n_clauses} "
                  f"solve={res.solve_s:.6f}s", flush=True)
    fields = list(rows[0].keys())
    out_csv = Path(args.out_csv)
    with out_csv.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)
    summary = {
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "solver": args.solver,
        "max_b": args.max_b,
        "n_runs": len(rows),
        "n_sat": sum(r["status"] == "SAT" for r in rows),
        "n_unsat": sum(r["status"] == "UNSAT" for r in rows),
        "total_wall_s": time.perf_counter() - t0,
        "rows": rows,
    }
    Path(args.out_json).write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(f"wrote {out_csv} and {args.out_json}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
