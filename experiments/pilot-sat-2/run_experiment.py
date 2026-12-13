#!/usr/bin/env python3
"""Bounded search for affine natural-number matrix interpretations.

Run from the repository root:
  experiments/pilot-sat-2/.venv/bin/python experiments/pilot-sat-2/run_experiment.py

The exact SRS and the certificate conditions are in SRS.md and matrix_search.py.
"""
from __future__ import annotations
import csv, json, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from matrix_search import solve_affine, check_affine_certificate

SYSTEM = {
    "name": "odd-run-carry-toy",
    "alphabet": ["0", "1"],
    "rules": [["111", "1101"], ["00", "0"], ["11", "1"]],
}
DIMENSIONS = [1, 2, 3]
BOUNDS = [1, 2, 3, 4]          # entries/constants are in [0, B]
TIMEOUT_MS = 5000
SAMPLE_POINTS = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (2, 3, 0),
                  (3, 0, 2), (1, 1, 1), (5, 2, 7), (11, 4, 1)]

def main():
    rows = []
    certificates = {}
    t_all = time.monotonic()
    for d in DIMENSIONS:
        for Bm in BOUNDS:
            for Bb in BOUNDS:
                system = dict(SYSTEM, dimension=d, entry_upper_bound=Bm,
                              constant_upper_bound=Bb)
                out = solve_affine(system, timeout_ms=TIMEOUT_MS, seed=0)
                row = {
                    "dimension": d,
                    "matrix_bound": Bm,
                    "constant_bound": Bb,
                    "status": out["status"],
                    "seconds": out.get("seconds"),
                    "reason": out.get("reason", ""),
                }
                if out["status"] == "sat":
                    pts = [tuple(p[i] for i in range(d)) for p in SAMPLE_POINTS]
                    ver = check_affine_certificate(
                        system, out["matrices"], out["constants"],
                        sample_points=pts)
                    row["certificate_check_ok"] = ver["ok"]
                    row["matrices"] = out["matrices"]
                    row["constants"] = out["constants"]
                    if d not in certificates:
                        certificates[d] = {
                            "system": SYSTEM,
                            "dimension": d,
                            "matrix_bound": Bm,
                            "constant_bound": Bb,
                            "matrices": out["matrices"],
                            "constants": out["constants"],
                            "search_seconds": out["seconds"],
                            "check": ver,
                        }
                rows.append(row)
                print(json.dumps(row, sort_keys=True), flush=True)

    elapsed = time.monotonic() - t_all
    summary = {
        "system": SYSTEM,
        "dimensions": DIMENSIONS,
        "bounds": BOUNDS,
        "timeout_ms_per_query": TIMEOUT_MS,
        "queries": len(rows),
        "total_seconds": elapsed,
        "counts": {},
        "first_certificates": {str(d): certificates.get(d) for d in DIMENSIONS},
    }
    for d in DIMENSIONS:
        sub = [r for r in rows if r["dimension"] == d]
        summary["counts"][str(d)] = {
            s: sum(1 for r in sub if r["status"] == s)
            for s in ("sat", "unsat", "unknown")
        }
    (HERE / "search_results.json").write_text(
        json.dumps({"rows": rows, "summary": summary}, indent=2) + "\n")
    with (HERE / "search_results.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=[
            "dimension", "matrix_bound", "constant_bound", "status",
            "seconds", "reason", "certificate_check_ok"], extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow(r)
    for d, cert in certificates.items():
        (HERE / f"certificate_d{d}.json").write_text(
            json.dumps(cert, indent=2) + "\n")
    (HERE / "search_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n")
    print("SUMMARY " + json.dumps(summary, sort_keys=True), flush=True)
    return 0 if all(v.get("certificate_check_ok", True)
                    for v in certificates.values()) else 1

if __name__ == "__main__":
    raise SystemExit(main())
