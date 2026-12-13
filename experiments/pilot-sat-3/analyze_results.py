#!/usr/bin/env python3
"""Summarise the b=24 sweep and the bit-width scaling CSV into JSON/Markdown."""
from __future__ import annotations

import argparse
import csv
import json
import statistics
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List


def read_csv(path: Path) -> List[Dict[str, str]]:
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def fnum(row: Dict[str, str], key: str) -> float:
    return float(row[key] or 0.0)


def summarize_sweep(rows: List[Dict[str, str]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for c in sorted({int(r["c"]) for r in rows}):
        rs = [r for r in rows if int(r["c"]) == c]
        sat = [r for r in rs if r["status"] == "SAT"]
        unsat = [r for r in rs if r["status"] == "UNSAT"]
        timedout = [r for r in rs if r["status"] == "TIMEOUT"]
        errors = [r for r in rs if r["status"] == "ERROR"]
        resolved = [r for r in rs if r["status"] in ("SAT", "UNSAT")]
        vars_ = [int(r["n_vars"]) for r in resolved]
        cls_ = [int(r["n_clauses"]) for r in resolved]
        times = [fnum(r, "total_s") for r in resolved]
        slowest = max(resolved, key=lambda r: fnum(r, "total_s"))
        per_L: Dict[int, Dict[str, int]] = {}
        for L in sorted({int(r["L"]) for r in rs}):
            lr = [r for r in rs if int(r["L"]) == L]
            per_L[L] = {
                "instances": len(lr),
                "sat": sum(r["status"] == "SAT" for r in lr),
                "unsat": sum(r["status"] == "UNSAT" for r in lr),
                "timeout": sum(r["status"] == "TIMEOUT" for r in lr),
                "error": sum(r["status"] == "ERROR" for r in lr),
            }
        cycles = []
        for r in sat:
            for cyc in json.loads(r["cycles_json"]):
                cycles.append({
                    "c": c, "b": int(r["b"]), "L": int(r["L"]), "K": int(r["K"]),
                    "n_vars": int(r["n_vars"]), "n_clauses": int(r["n_clauses"]),
                    "build_s": fnum(r, "build_s"), "solve_s": fnum(r, "solve_s"),
                    "total_s": fnum(r, "total_s"), "cycle": cyc,
                })
        out[str(c)] = {
            "n_instances": len(rs),
            "n_sat_instances": len(sat),
            "n_unsat_instances": len(unsat),
            "n_timeout_instances": len(timedout),
            "n_error_instances": len(errors),
            "n_resolved": len(resolved),
            "n_cycles": len(cycles),
            "formula_vars_min": min(vars_),
            "formula_vars_max": max(vars_),
            "formula_clauses_min": min(cls_),
            "formula_clauses_max": max(cls_),
            "resolved_total_s_sum": sum(times),
            "median_resolved_total_s": statistics.median(times),
            "max_resolved_total_s": max(times),
            "slowest_resolved": {
                "L": int(slowest["L"]), "K": int(slowest["K"]),
                "status": slowest["status"], "n_vars": int(slowest["n_vars"]),
                "n_clauses": int(slowest["n_clauses"]), "total_s": fnum(slowest, "total_s"),
            },
            "per_L": per_L,
            "cycles": sorted(cycles, key=lambda x: (x["L"], x["K"], x["cycle"][0])),
        }
    return out


def summarize_scaling(rows: List[Dict[str, str]]) -> List[Dict[str, Any]]:
    groups: Dict[tuple, List[Dict[str, str]]] = defaultdict(list)
    for r in rows:
        groups[(int(r["c"]), int(r["L"]), int(r["K"]))].append(r)
    out = []
    for (c, L, K), rs in sorted(groups.items()):
        rs = sorted(rs, key=lambda r: int(r["b"]))
        sat = [r for r in rs if r["status"] == "SAT"]
        first_sat = sat[0] if sat else None
        out.append({
            "c": c, "L": L, "K": K,
            "b_values": [int(r["b"]) for r in rs],
            "n_runs": len(rs),
            "n_sat": len(sat),
            "first_sat_b": int(first_sat["b"]) if first_sat else None,
            "first_sat_vars": int(first_sat["n_vars"]) if first_sat else None,
            "first_sat_clauses": int(first_sat["n_clauses"]) if first_sat else None,
            "first_sat_total_s": fnum(first_sat, "total_s") if first_sat else None,
            "max_b_row": {
                "b": int(rs[-1]["b"]), "status": rs[-1]["status"],
                "n_vars": int(rs[-1]["n_vars"]), "n_clauses": int(rs[-1]["n_clauses"]),
                "solve_s": fnum(rs[-1], "solve_s"), "total_s": fnum(rs[-1], "total_s"),
                "canonical_cycle": json.loads(rs[-1]["canonical_cycle"]),
            },
            "max_total_s": max(fnum(r, "total_s") for r in rs),
            "max_total_row": {
                "b": int(max(rs, key=lambda r: fnum(r, "total_s"))["b"]),
                "solve_s": max(fnum(r, "solve_s") for r in rs),
            },
        })
    return out


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--sweep-csv", required=True)
    p.add_argument("--scaling-csv", required=True)
    p.add_argument("--out-json", required=True)
    p.add_argument("--out-md", required=True)
    args = p.parse_args()

    sweep_rows = read_csv(Path(args.sweep_csv))
    scaling_rows = read_csv(Path(args.scaling_csv))
    report = {
        "sweep": summarize_sweep(sweep_rows),
        "scaling": summarize_scaling(scaling_rows),
    }
    Path(args.out_json).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")

    lines = []
    lines.append("# Pilot SAT-3 summary tables\n")
    lines.append("Generated by `python3 experiments/pilot-sat-3/analyze_results.py ...`.\n")
    lines.append("## b=24 sweep, exact periods L <= 30\n")
    for c, s in report["sweep"].items():
        lines.append(f"### c={c}\n")
        lines.append(f"- instances: {s['n_instances']} ({s['n_sat_instances']} SAT, {s['n_unsat_instances']} UNSAT, {s['n_timeout_instances']} TIMEOUT, {s['n_error_instances']} ERROR)")
        lines.append(f"- distinct cycles found: {s['n_cycles']}")
        lines.append(f"- resolved CNF sizes: variables {s['formula_vars_min']}..{s['formula_vars_max']}, clauses {s['formula_clauses_min']}..{s['formula_clauses_max']}")
        lines.append(f"- resolved build+solve time sum: {s['resolved_total_s_sum']:.6f} s; median {s['median_resolved_total_s']:.6f} s; max {s['max_resolved_total_s']:.6f} s")
        lines.append(f"- slowest resolved: L={s['slowest_resolved']['L']}, K={s['slowest_resolved']['K']}, {s['slowest_resolved']['status']}, {s['slowest_resolved']['n_vars']} vars, {s['slowest_resolved']['n_clauses']} clauses, {s['slowest_resolved']['total_s']:.6f} s")
        lines.append("")
        lines.append("| L | instances | SAT | UNSAT | TIMEOUT | ERROR |")
        lines.append("|---|---|---|---|---|---|")
        for L, d in s["per_L"].items():
            lines.append(f"| {L} | {d['instances']} | {d['sat']} | {d['unsat']} | {d['timeout']} | {d['error']} |")
        lines.append("")
        for cyc in s["cycles"]:
            lines.append(f"- L={cyc['L']}, K={cyc['K']}, vars={cyc['n_vars']}, clauses={cyc['n_clauses']}, "
                         f"build={cyc['build_s']:.6f} s, solve={cyc['solve_s']:.6f} s: `{cyc['cycle']}`")
        lines.append("")
    lines.append("## Bit-width scaling\n")
    lines.append("| c | L | K | first SAT b | vars | clauses | total s at first SAT | max b | status at max b | vars | clauses | solve s at max b |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|---|---|")
    for s in report["scaling"]:
        m = s["max_b_row"]
        lines.append(
            f"| {s['c']} | {s['L']} | {s['K']} | {s['first_sat_b']} | {s['first_sat_vars']} | "
            f"{s['first_sat_clauses']} | {s['first_sat_total_s']:.6f} | {m['b']} | {m['status']} | "
            f"{m['n_vars']} | {m['n_clauses']} | {m['solve_s']:.6f} |"
        )
    lines.append("")
    Path(args.out_md).write_text("\n".join(lines) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
