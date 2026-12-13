#!/usr/bin/env python3
"""Render the cycles found by SAT and by the independent exhaustive search."""
from __future__ import annotations

import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "cycles_found.md"


def main() -> int:
    lines = ["# Cycles found", ""]
    lines.append("## SAT-found cycles (b=24, exact period L, all numbers < 2^24)")
    lines.append("")
    lines.append("| source file | c | L | K | vars | clauses | build s | solve s | total s | cycle |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|")
    with (HERE / "timed_sweep_b24.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            if row["status"] != "SAT":
                continue
            for cyc in json.loads(row["cycles_json"]):
                lines.append(
                    "| timed_sweep_b24.csv | {} | {} | {} | {} | {} | {:.6f} | {:.6f} | {:.6f} | `{}` |".format(
                        row["c"], row["L"], row["K"], row["n_vars"], row["n_clauses"],
                        float(row["build_s"]), float(row["solve_s"]), float(row["total_s"]), cyc,
                    )
                )
    d = json.loads((HERE / "target_c5_b24_L27_K17.json").read_text())
    for cyc in d["cycles"]:
        lines.append(
            "| target_c5_b24_L27_K17.json | {} | {} | {} | {} | {} | {:.6f} | {:.6f} | {:.6f} | `{}` |".format(
                d["c"], d["L"], d["K"], d["n_vars"], d["n_clauses"],
                d["build_s"], d["solve_s"], d["total_s"], cyc,
            )
        )
    lines.extend(["", "## Independent exhaustive ground truth for all cycles below 2^24", ""])
    lines.append("| c | L | K | cycle |")
    lines.append("|---|---|---|---|")
    for c in (1, 5):
        d = json.loads((HERE / f"exhaustive_c{c}_b24.json").read_text())
        for row in d["cycles"]:
            lines.append(f"| {row['c']} | {row['L']} | {row['K']} | `{row['cycle']}` |")
    lines.append("")
    OUT.write_text("\n".join(lines) + "\n")
    print(f"wrote {OUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
